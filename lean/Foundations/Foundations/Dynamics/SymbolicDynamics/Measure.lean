/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Metrizable.Basic

/-!
# Measures on one-sided sequence spaces over a finite alphabet

For a finite alphabet `α`, a measure on `ℕ → α` is determined by its values on cylinders
`{x | x 0 = w 0, …, x (n-1) = w (n-1)}`, and every consistent family of cylinder weights arises
this way (Kolmogorov extension, finite-alphabet case, proved here from compactness of the space
of probability measures). Shift invariance is the left-extension identity on cylinder weights,
weak convergence of probability measures is convergence of every cylinder weight, and weak limit
points of empirical measures along an orbit are invariant.

## Main definitions

* `SymbolicDynamics.OneSided.initSeg n x`: the first `n` letters of `x : ℕ → α`.
* `SymbolicDynamics.OneSided.wordCylinder w`: sequences beginning with the word `w : Fin n → α`.
* `SymbolicDynamics.OneSided.shift`: the one-sided shift `x ↦ (n ↦ x (n + 1))`.

## Main results

* `SymbolicDynamics.OneSided.ext_of_wordCylinder`: finite measures agreeing on cylinders are equal.
* `SymbolicDynamics.OneSided.existsUnique_isProbabilityMeasure_wordCylinder`: consistent weights
  of total mass one come from a unique probability measure.
* `SymbolicDynamics.OneSided.measurePreserving_shift_iff`: shift invariance is the identity
  `∑ a, μ [a w] = μ [w]` on cylinder weights.
* `SymbolicDynamics.OneSided.tendsto_iff_forall_wordCylinder`: weak convergence is convergence of
  cylinder weights.
* `MeasureTheory.measurePreserving_of_mapClusterPt_empiricalMeasure`: weak limit points of
  empirical measures of a continuous map are invariant.

## Implementation notes

`Mathlib.Dynamics.SymbolicDynamics.Basic` works with `G → A` for a monoid `G` and the
multiplicative shift; here the index is `ℕ` and `shift` is defined directly, so that
`shift x n = x (n + 1)` holds by definition.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace MeasureTheory

/-- Every weak limit point of the empirical measures along an orbit of a continuous map is
invariant under that map. -/
theorem measurePreserving_of_mapClusterPt_empiricalMeasure {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X] [MeasurableSingletonClass X]
    {f : X → X} (hf : Continuous f) (x : X) {μ : ProbabilityMeasure X}
    (hμ : MapClusterPt μ atTop fun n => (empiricalMeasure f x n).toProbabilityMeasure) :
    MeasurePreserving f μ μ := by
  refine ⟨hf.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_⟩
  rw [integral_map hf.aemeasurable g.continuous.aestronglyMeasurable]
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hμ (g := g) ?_
  simpa using tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder f x g
    (g.isBounded_range.subset (Set.range_comp_subset_range _ _))

end MeasureTheory

namespace SymbolicDynamics.OneSided

variable {α : Type*}

/-- The initial segment of length `n` of a one-sided sequence. -/
def initSeg (n : ℕ) (x : ℕ → α) : Fin n → α := fun i => x i

/-- The cylinder of sequences that begin with the word `w`. -/
def wordCylinder {n : ℕ} (w : Fin n → α) : Set (ℕ → α) := initSeg n ⁻¹' {w}

/-- The one-sided shift. -/
def shift (x : ℕ → α) : ℕ → α := fun n => x (n + 1)

/-- Membership in a word cylinder, letter by letter. -/
lemma mem_wordCylinder {n : ℕ} {w : Fin n → α} {x : ℕ → α} :
    x ∈ wordCylinder w ↔ ∀ i : Fin n, x i = w i := by
  simp [wordCylinder, initSeg, funext_iff]

/-- The cylinder of the empty word is everything. -/
@[simp] lemma wordCylinder_zero (w : Fin 0 → α) : wordCylinder w = univ := by
  ext x; simp [mem_wordCylinder]

/-- Restriction of a word to a shorter prefix. -/
def restr {m n : ℕ} (h : m ≤ n) (w : Fin n → α) : Fin m → α := fun i => w (Fin.castLE h i)

/-- Restricting an initial segment gives a shorter initial segment. -/
lemma restr_initSeg {m n : ℕ} (h : m ≤ n) (x : ℕ → α) :
    restr h (initSeg n x) = initSeg m x := rfl

/-- Sets determined by a finite prefix. -/
def prefixSets (α : Type*) : Set (Set (ℕ → α)) :=
  {S | ∃ (n : ℕ) (T : Set (Fin n → α)), S = initSeg n ⁻¹' T}

/-- Sets determined by a finite prefix form a π-system. -/
lemma isPiSystem_prefixSets : IsPiSystem (prefixSets α) := by
  rintro _ ⟨m, T, rfl⟩ _ ⟨n, U, rfl⟩ _
  refine ⟨max m n, restr (le_max_left m n) ⁻¹' T ∩ restr (le_max_right m n) ⁻¹' U, ?_⟩
  ext x; simp [restr_initSeg]

/-- The shift preimage of `[w]` is the disjoint union of the cylinders `[a w]`. -/
lemma shift_preimage_wordCylinder {n : ℕ} (w : Fin n → α) :
    shift ⁻¹' wordCylinder w = ⋃ a, wordCylinder (Fin.cons a w : Fin (n + 1) → α) := by
  ext x
  simp only [mem_preimage, mem_wordCylinder, mem_iUnion, shift]
  constructor
  · intro h
    refine ⟨x 0, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using h j
  · rintro ⟨a, h⟩ i
    simpa using h i.succ

/-! ### Consistent weights -/

section Consistent

variable [Fintype α] [DecidableEq α]


omit [Fintype α] [DecidableEq α] in
/-- Restricting `snoc u a` to at most `m` letters ignores `a`. -/
lemma restr_snoc {n m : ℕ} (h : n ≤ m + 1) (h' : n ≤ m) (u : Fin m → α) (a : α) :
    restr h (Fin.snoc u a : Fin (m + 1) → α) = restr h' u := by
  funext i
  have : (Fin.castLE h i) = Fin.castSucc (Fin.castLE h' i) := Fin.ext rfl
  show (Fin.snoc (α := fun _ => α) u a) (Fin.castLE h i) = u (Fin.castLE h' i)
  rw [this, Fin.snoc_castSucc]

omit [Fintype α] [DecidableEq α] in
/-- Restriction to the full length is the identity. -/
lemma restr_self {n : ℕ} (w : Fin n → α) : restr le_rfl w = w := rfl

/-- Consistent weights sum correctly over all extensions of a word. -/
lemma sum_extensions (p : ∀ n, (Fin n → α) → NNReal)
    (hp : ∀ n (w : Fin n → α), ∑ a, p (n + 1) (Fin.snoc w a) = p n w)
    {n : ℕ} (v : Fin n → α) :
    ∀ k : ℕ, ∑ w : Fin (n + k) → α,
      (if restr (Nat.le_add_right n k) w = v then p (n + k) w else 0) = p n v
  | 0 => by
      show (∑ w : Fin n → α, if w = v then p n w else 0) = p n v
      simp
  | k + 1 => by
      show (∑ w : Fin (n + k + 1) → α,
        if restr (Nat.le_add_right n (k + 1)) w = v then p (n + k + 1) w else 0) = p n v
      rw [← sum_extensions p hp v k, ← (Fin.snocEquiv (fun _ => α)).sum_comp,
        Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [Fin.snocEquiv_apply]
      have e := fun a => restr_snoc (Nat.le_add_right n (k + 1)) (Nat.le_add_right n k) u a
      simp only [e]
      split_ifs <;> simp [hp]

end Consistent

variable [MeasurableSpace α]

/-- Initial segments depend measurably on the sequence. -/
lemma measurable_initSeg (n : ℕ) : Measurable (initSeg n : (ℕ → α) → Fin n → α) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

/-- The shift is measurable. -/
lemma measurable_shift : Measurable (shift : (ℕ → α) → ℕ → α) :=
  Measurable.of_eval fun i => measurable_pi_apply (i + 1)

variable [Fintype α] [MeasurableSingletonClass α]

/-- Every set determined by an initial segment is measurable. -/
lemma measurableSet_initSeg_preimage {n : ℕ} (T : Set (Fin n → α)) :
    MeasurableSet (initSeg n ⁻¹' T) :=
  measurable_initSeg n T.toFinite.measurableSet

/-- Word cylinders are measurable. -/
lemma measurableSet_wordCylinder {n : ℕ} (w : Fin n → α) : MeasurableSet (wordCylinder w) :=
  measurableSet_initSeg_preimage _

/-- The product σ-algebra is generated by sets determined by finite prefixes. -/
lemma pi_eq_generateFrom_prefixSets :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → α)) =
      MeasurableSpace.generateFrom (prefixSets α) := by
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨i, A, -, rfl⟩
    refine ⟨i + 1, {w | w (Fin.last i) ∈ A}, ?_⟩
    ext x; simp [initSeg]
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, T, rfl⟩
    exact measurableSet_initSeg_preimage T

/-- The measure of a set determined by the first `n` letters is the sum of its cylinder weights. -/
lemma measure_initSeg_preimage (μ : Measure (ℕ → α)) {n : ℕ} (T : Set (Fin n → α)) :
    μ (initSeg n ⁻¹' T) = ∑ w ∈ T.toFinite.toFinset, μ (wordCylinder w) := by
  have : initSeg n ⁻¹' T = ⋃ w ∈ T.toFinite.toFinset, wordCylinder w := by
    ext x; simp [wordCylinder]
  rw [this, measure_biUnion_finset]
  · intro v _ w _ hvw
    exact Disjoint.preimage _ (disjoint_singleton.mpr hvw)
  · intro w _; exact measurableSet_wordCylinder w

/-- Two finite measures on a finite-alphabet sequence space are equal as soon as they agree on
every cylinder. -/
theorem ext_of_wordCylinder {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (w : Fin n → α), μ (wordCylinder w) = ν (wordCylinder w)) :
    μ = ν := by
  refine ext_of_generate_finite _ pi_eq_generateFrom_prefixSets isPiSystem_prefixSets ?_ ?_
  · rintro _ ⟨n, T, rfl⟩
    simp only [measure_initSeg_preimage, h]
  · simpa using h 0 Fin.elim0


/-- The measure of the shift preimage of `[w]` is `∑ a, μ [a w]`. -/
lemma measure_shift_preimage_wordCylinder (μ : Measure (ℕ → α)) {n : ℕ} (w : Fin n → α) :
    μ (shift ⁻¹' wordCylinder w) =
      ∑ a, μ (wordCylinder (Fin.cons a w : Fin (n + 1) → α)) := by
  rw [shift_preimage_wordCylinder, measure_iUnion]
  · exact tsum_fintype _
  · intro a b hab
    refine Disjoint.preimage _ (disjoint_singleton.mpr ?_)
    intro h; exact hab (by simpa using congr_fun h 0)
  · intro a; exact measurableSet_wordCylinder _

/-- A finite measure on `ℕ → α` is shift-invariant iff its cylinder weights satisfy the
left-extension (stationarity) condition. -/
theorem measurePreserving_shift_iff {μ : Measure (ℕ → α)} [IsFiniteMeasure μ] :
    MeasurePreserving shift μ μ ↔
      ∀ (n : ℕ) (w : Fin n → α),
        ∑ a, μ (wordCylinder (Fin.cons a w : Fin (n + 1) → α)) = μ (wordCylinder w) := by
  constructor
  · intro h n w
    rw [← measure_shift_preimage_wordCylinder,
      h.measure_preimage (measurableSet_wordCylinder w).nullMeasurableSet]
  · intro h
    refine ⟨measurable_shift, ?_⟩
    have : IsFiniteMeasure (μ.map shift) := inferInstance
    refine ext_of_wordCylinder fun n w => ?_
    rw [Measure.map_apply measurable_shift (measurableSet_wordCylinder w),
      measure_shift_preimage_wordCylinder, h]

/-! ### Existence from consistent weights -/

section Existence

open scoped NNReal ENNReal

variable [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α] [DecidableEq α]

/-- Extend a finite word by a constant letter. -/
def extend {n : ℕ} (a₀ : α) (w : Fin n → α) : ℕ → α :=
  fun i => if h : i < n then w ⟨i, h⟩ else a₀

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [TopologicalSpace α]
  [DiscreteTopology α] [BorelSpace α] [DecidableEq α] in
/-- The initial segments of `extend a₀ w` are restrictions of `w`. -/
lemma initSeg_extend {m n : ℕ} (h : m ≤ n) (a₀ : α) (w : Fin n → α) :
    initSeg m (extend a₀ w) = restr h w := by
  funext i
  simp [initSeg, extend, restr, show (i : ℕ) < n from lt_of_lt_of_le i.2 h]
  rfl

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] [DecidableEq α] in
/-- Word cylinders are clopen. -/
lemma isClopen_wordCylinder {n : ℕ} (w : Fin n → α) : IsClopen (wordCylinder w) := by
  have hc : Continuous (initSeg n : (ℕ → α) → Fin n → α) :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  exact (isClopen_discrete {w}).preimage hc

/-- The `N`-th finite approximation: mass `p N w` at the eventually constant extension of `w`. -/
noncomputable def approx (p : ∀ n, (Fin n → α) → ℝ≥0) (a₀ : α) (N : ℕ) :
    Measure (ℕ → α) :=
  ∑ w : Fin N → α, (p N w : ℝ≥0∞) • Measure.dirac (extend a₀ w)

omit [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α] in
/-- The `(n + k)`-th approximation gives a length-`n` cylinder its prescribed weight. -/
lemma approx_wordCylinder (p : ∀ n, (Fin n → α) → ℝ≥0)
    (hp : ∀ n (w : Fin n → α), ∑ a, p (n + 1) (Fin.snoc w a) = p n w)
    (a₀ : α) {n : ℕ} (v : Fin n → α) (k : ℕ) :
    approx p a₀ (n + k) (wordCylinder v) = p n v := by
  rw [approx, _root_.sum_apply, ← sum_extensions p hp v k]
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Pi.smul_apply, Measure.dirac_apply' _ (measurableSet_wordCylinder v), smul_eq_mul]
  by_cases hw : restr (Nat.le_add_right n k) w = v
  · have : extend a₀ w ∈ wordCylinder v := by
      simp [wordCylinder, initSeg_extend (Nat.le_add_right n k), hw]
    simp [hw, this]
  · have : extend a₀ w ∉ wordCylinder v := by
      simp [wordCylinder, initSeg_extend (Nat.le_add_right n k), hw]
    simp [hw, this]

/-- **Kolmogorov extension for a finite alphabet.** Consistent nonnegative weights on words
with total mass one are the cylinder weights of a unique probability measure on `ℕ → α`. -/
theorem exists_isProbabilityMeasure_wordCylinder [Nonempty α]
    (p : ∀ n, (Fin n → α) → ℝ≥0)
    (hp : ∀ n (w : Fin n → α), ∑ a, p (n + 1) (Fin.snoc w a) = p n w)
    (h0 : p 0 Fin.elim0 = 1) :
    ∃ μ : Measure (ℕ → α), IsProbabilityMeasure μ ∧
      ∀ n (w : Fin n → α), μ (wordCylinder w) = p n w := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hprob : ∀ N, IsProbabilityMeasure (approx p a₀ N) := fun N => by
    constructor
    have := approx_wordCylinder p hp a₀ (Fin.elim0 : Fin 0 → α) N
    simpa [h0] using this
  let u : ℕ → ProbabilityMeasure (ℕ → α) := fun N => ⟨approx p a₀ N, hprob N⟩
  obtain ⟨μ, -, hμ⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := u) (by simp)
  obtain ⟨U, hU, hUμ⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  refine ⟨μ, inferInstance, fun n w => ?_⟩
  have h1 :=
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hUμ (isClopen_wordCylinder w)
  have h2 : Tendsto (fun N => u N (wordCylinder w)) U (𝓝 (p n w)) := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.Eventually.mono (hU (eventually_ge_atTop n)) fun N hN => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    simp [u, approx_wordCylinder p hp a₀ w k]
  have := tendsto_nhds_unique h1 h2
  rw [← this]
  simp [ProbabilityMeasure.coeFn_def]

/-- **Kolmogorov extension for a finite alphabet**, with uniqueness. -/
theorem existsUnique_isProbabilityMeasure_wordCylinder [Nonempty α]
    (p : ∀ n, (Fin n → α) → ℝ≥0)
    (hp : ∀ n (w : Fin n → α), ∑ a, p (n + 1) (Fin.snoc w a) = p n w)
    (h0 : p 0 Fin.elim0 = 1) :
    ∃! μ : Measure (ℕ → α), IsProbabilityMeasure μ ∧
      ∀ n (w : Fin n → α), μ (wordCylinder w) = p n w := by
  obtain ⟨μ, hμ, hμp⟩ := exists_isProbabilityMeasure_wordCylinder p hp h0
  exact ⟨μ, ⟨hμ, hμp⟩,
    fun ν hν => (ext_of_wordCylinder fun n w => by rw [hμp, hν.2]).symm⟩

end Existence

/-! ### Weak convergence and cylinders -/

section Weak

open scoped NNReal

variable [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]

/-- On a finite-alphabet sequence space, weak convergence of probability measures is
convergence of every cylinder weight. -/
theorem tendsto_iff_forall_wordCylinder {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure (ℕ → α)}
    {μ : ProbabilityMeasure (ℕ → α)} :
    Tendsto μs L (𝓝 μ) ↔ ∀ (n : ℕ) (w : Fin n → α),
      Tendsto (fun i => μs i (wordCylinder w)) L (𝓝 (μ (wordCylinder w))) := by
  refine ⟨fun h n w =>
      ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto h (isClopen_wordCylinder w),
    fun h => tendsto_nhds_of_unique_mapClusterPt fun ν hν => ?_⟩
  obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_wordCylinder fun n w => ?_
  have h1 :=
    ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hUν (isClopen_wordCylinder w)
  have h2 := (h n w).mono_left hU
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, tendsto_nhds_unique h1 h2]

/-- Every weak limit point of the empirical measures along a sequence is shift-invariant. -/
theorem measurePreserving_shift_of_mapClusterPt (x : ℕ → α)
    {μ : ProbabilityMeasure (ℕ → α)}
    (hμ : MapClusterPt μ atTop fun n => (empiricalMeasure shift x n).toProbabilityMeasure) :
    MeasurePreserving shift (μ : Measure (ℕ → α)) μ :=
  measurePreserving_of_mapClusterPt_empiricalMeasure
    (continuous_pi fun i => continuous_apply (i + 1)) x hμ

end Weak

end SymbolicDynamics.OneSided

