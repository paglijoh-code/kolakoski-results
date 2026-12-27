/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.ENat.Lattice

/-!
# Kac's lemma and the Kakutani tower formula

Let `f : X → X` preserve a finite measure `μ` and let `A` be a measurable set. The *return time*
of `x` to `A` is the first `n ≥ 1` with `f^[n] x ∈ A` (in `ℕ∞`, `⊤` if there is none). The
*levels* of the Kakutani tower over `A` are the sets `kacLevel f A n` of points of `A` that do not
come back to `A` at the times `1, …, n`. We prove, with no invertibility assumption on `f`:

* `MeasureTheory.ae_returnTime_lt_top`: almost every point of `A` returns to `A`;
* `MeasureTheory.sum_map_restrict_kacLevel`: **the tower formula**. The measures `μ` restricted to
  the `n`-th level and pushed forward by `f^[n]` add up to `μ` restricted to the set
  `hitSet f A = ⋃ n, f^[n] ⁻¹' A` of points that ever visit `A`;
* `MeasureTheory.lintegral_hitSet_eq_tsum`: the same statement for integrals:
  `∫⁻ x in hitSet f A, g x ∂μ = ∑' n, ∫⁻ x in kacLevel f A n, g (f^[n] x) ∂μ`;
* `MeasureTheory.lintegral_returnTime`: **Kac's lemma**,
  `∫⁻ x in A, returnTime f A x ∂μ = μ (hitSet f A)`;
* `MeasureTheory.measurePreserving_inducedMap`: the induced (first-return) map
  `x ↦ f^[returnTime f A x] x` preserves `μ` restricted to `A`;
* `Ergodic.lintegral_returnTime`: for an ergodic probability measure and `μ A ≠ 0`,
  the mean return time to `A` is `1`, i.e. `∫⁻ x in A, returnTime f A x ∂μ = 1`.

## Implementation notes

The proof is a telescoping argument on the sets `avoidSet f A n` of points that stay outside `A`
during the times `0, …, n - 1`. The invariance of the induced map is deduced from the tower
formula applied to `f ⁻¹' B`.
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal

/-- A value in `ℕ∞`, as an extended real, is the number of naturals below it. -/
theorem ENat.toENNReal_eq_tsum (k : ℕ∞) :
    (k : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < k then 1 else 0 := by
  induction k using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ite_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    rw [tsum_eq_sum (s := Finset.range m) fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      simp [Nat.cast_lt, not_lt.2 hn]]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) fun n hn => by
      simp only [show (n : ℕ∞) < m by simpa [Nat.cast_lt] using Finset.mem_range.1 hn,
        ↓reduceIte]]
    simp

namespace MeasureTheory

variable {X : Type*} {f : X → X} {A B : Set X}

/-- The set of points that stay outside `A` at the times `0, …, n - 1`. -/
def avoidSet (f : X → X) (A : Set X) (n : ℕ) : Set X := {x | ∀ j < n, f^[j] x ∉ A}

/-- The `n`-th level of the Kakutani tower over `A`: points of `A` that do not come back to `A`
at the times `1, …, n`. -/
def kacLevel (f : X → X) (A : Set X) (n : ℕ) : Set X := A ∩ f ⁻¹' avoidSet f A n

/-- The set of points that visit `A` at some time `n ≥ 0`. -/
def hitSet (f : X → X) (A : Set X) : Set X := ⋃ n, f^[n] ⁻¹' A

/-- The first return time of `x` to `A`: the least `n ≥ 1` with `f^[n] x ∈ A`, or `⊤`. -/
noncomputable def returnTime (f : X → X) (A : Set X) (x : X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 0 < n ∧ f^[n] x ∈ A), (n : ℕ∞)

@[simp]
theorem avoidSet_zero : avoidSet f A 0 = univ := by
  ext x; simp [avoidSet]

theorem avoidSet_succ (n : ℕ) : avoidSet f A (n + 1) = Aᶜ ∩ f ⁻¹' avoidSet f A n := by
  ext x
  simp only [avoidSet, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage]
  constructor
  · intro h
    exact ⟨h 0 n.succ_pos, fun j hj => by
      rw [← Function.iterate_succ_apply]; exact h (j + 1) (by omega)⟩
  · rintro ⟨h0, h⟩ j hj
    rcases j with _ | j
    · exact h0
    · rw [Function.iterate_succ_apply]; exact h j (by omega)

theorem avoidSet_succ_subset (n : ℕ) : avoidSet f A (n + 1) ⊆ avoidSet f A n :=
  fun _ hx j hj => hx j (by omega)

theorem antitone_avoidSet : Antitone (avoidSet f A) :=
  antitone_nat_of_succ_le avoidSet_succ_subset

theorem subset_hitSet : A ⊆ hitSet f A := fun _ hx => mem_iUnion.2 ⟨0, hx⟩

theorem preimage_hitSet_subset : f ⁻¹' hitSet f A ⊆ hitSet f A := by
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩

theorem iInter_avoidSet : ⋂ n, avoidSet f A n = (hitSet f A)ᶜ := by
  ext x
  simp only [mem_iInter, avoidSet, mem_ofPred_eq, hitSet, mem_compl_iff, mem_iUnion,
    mem_preimage, not_exists]
  exact ⟨fun h n => h (n + 1) n (by omega), fun h _ j _ => h j⟩

theorem returnTime_eq_top_iff {x : X} : returnTime f A x = ⊤ ↔ ∀ j, f^[j + 1] x ∉ A := by
  simp only [returnTime, iInf₂_eq_top, ENat.natCast_ne_top, imp_false, not_and]
  exact ⟨fun h j => h (j + 1) j.succ_pos, fun h n hn => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; exact h j⟩

theorem lt_returnTime_iff {x : X} {n : ℕ} :
    (n : ℕ∞) < returnTime f A x ↔ f x ∈ avoidSet f A n := by
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top n), returnTime, le_iInf₂_iff]
  simp only [avoidSet, mem_ofPred_eq, ← Function.iterate_succ_apply]
  constructor
  · intro h j hj hA
    have := h (j + 1) ⟨j.succ_pos, hA⟩
    exact absurd this (by norm_cast; omega)
  · rintro h k ⟨hk, hA⟩
    by_contra hlt
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact h j (by norm_cast at hlt; omega) hA


/-- The induced (first-return) map on `A`: `x ↦ f^[returnTime f A x] x`, and `x` itself when `x`
never returns. -/
noncomputable def inducedMap (f : X → X) (A : Set X) (x : X) : X :=
  f^[(returnTime f A x).toNat] x

theorem one_le_returnTime {x : X} : 1 ≤ returnTime f A x :=
  le_iInf₂ fun n hn => by exact_mod_cast hn.1

theorem returnTime_eq_succ_iff {x : X} {n : ℕ} :
    returnTime f A x = ((n + 1 : ℕ) : ℕ∞) ↔ f x ∈ avoidSet f A n ∧ f^[n + 1] x ∈ A := by
  constructor
  · intro h
    have h1 : f x ∈ avoidSet f A n := lt_returnTime_iff.1 (by rw [h]; exact_mod_cast n.lt_succ_self)
    refine ⟨h1, ?_⟩
    have h2 : f x ∉ avoidSet f A (n + 1) := fun h' =>
      (lt_returnTime_iff.2 h').ne' (by rw [h])
    simp only [avoidSet, mem_ofPred_eq, not_forall, not_not] at h2
    obtain ⟨j, hj, hjA⟩ := h2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact absurd hjA (h1 j hj)
    · rwa [Function.iterate_succ_apply]
  · rintro ⟨h1, h2⟩
    refine le_antisymm (iInf₂_le (n + 1) ⟨n.succ_pos, h2⟩) ?_
    rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top n)]
    exact lt_returnTime_iff.2 h1

theorem returnTime_eq_top_iff' {x : X} : returnTime f A x = ⊤ ↔ f x ∉ hitSet f A := by
  rw [returnTime_eq_top_iff]
  simp only [hitSet, mem_iUnion, mem_preimage, not_exists, Function.iterate_succ_apply]

theorem inducedMap_mem {x : X} (hx : x ∈ A) : inducedMap f A x ∈ A := by
  unfold inducedMap
  induction h : returnTime f A x using ENat.recTopCoe with
  | top => simpa using hx
  | coe k =>
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl; have := (one_le_returnTime (f := f) (A := A) (x := x)); rw [h] at this
        exact absurd this (by norm_num))
    have := (returnTime_eq_succ_iff.1 h).2
    rwa [show ((n + 1 : ℕ) : ℕ∞).toNat = n + 1 from ENat.toNat_natCast _]

variable [MeasurableSpace X] {μ : Measure X}

theorem measurableSet_avoidSet (hf : Measurable f) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (avoidSet f A n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [avoidSet_succ]; exact hA.compl.inter (hf ih)

theorem measurableSet_kacLevel (hf : Measurable f) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (kacLevel f A n) :=
  hA.inter (hf (measurableSet_avoidSet hf hA n))

theorem measurableSet_hitSet (hf : Measurable f) (hA : MeasurableSet A) :
    MeasurableSet (hitSet f A) :=
  MeasurableSet.iUnion fun n => hf.iterate n hA

theorem measurable_returnTime (hf : Measurable f) (hA : MeasurableSet A) :
    Measurable (returnTime f A) := by
  refine measurable_to_countable' fun k => ?_
  induction k using ENat.recTopCoe with
  | top =>
    have : returnTime f A ⁻¹' {⊤} = f ⁻¹' (hitSet f A)ᶜ := by
      ext x; simp [returnTime_eq_top_iff']
    rw [this]; exact hf (measurableSet_hitSet hf hA).compl
  | coe k =>
    rcases k with _ | n
    · have : returnTime f A ⁻¹' {((0 : ℕ) : ℕ∞)} = ∅ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro h; have := (one_le_returnTime (f := f) (A := A) (x := x)); rw [h] at this
        exact absurd this (by norm_num)
      rw [this]; exact MeasurableSet.empty
    · have : returnTime f A ⁻¹' {((n + 1 : ℕ) : ℕ∞)} =
          f ⁻¹' avoidSet f A n ∩ f^[n + 1] ⁻¹' A := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, returnTime_eq_succ_iff]
      rw [this]; exact (hf (measurableSet_avoidSet hf hA n)).inter (hf.iterate _ hA)

theorem measurable_inducedMap (hf : Measurable f) (hA : MeasurableSet A) :
    Measurable (inducedMap f A) := by
  have : Measurable fun p : X × ℕ∞ => f^[p.2.toNat] p.1 :=
    measurable_from_prod_countable_left fun k => hf.iterate k.toNat
  exact this.comp (measurable_id.prodMk (measurable_returnTime hf hA))

/-- Almost every point of `A` returns to `A` (Poincaré recurrence). -/
theorem ae_returnTime_lt_top [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) : ∀ᵐ x ∂μ, x ∈ A → returnTime f A x < ⊤ := by
  filter_upwards [hf.conservative.ae_mem_imp_frequently_image_mem hA.nullMeasurableSet]
    with x hx hxA
  obtain ⟨n, hn, hnA⟩ := frequently_atTop.1 (hx hxA) 1
  refine lt_of_le_of_lt (iInf₂_le n ⟨hn, hnA⟩) (ENat.natCast_lt_top n)

theorem measure_inter_returnTime_eq_top [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) : μ (A ∩ {x | returnTime f A x = ⊤}) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_returnTime_lt_top hf hA] with x hx ⟨hxA, htop⟩
  exact (hx hxA).ne htop

/-- Restricting the target to the points that visit `A` does not change the measure of a slice
of a tower level. -/
theorem measure_kacLevel_inter_hitSet [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) (n : ℕ) (B : Set X) :
    μ (kacLevel f A n ∩ f^[n] ⁻¹' (B ∩ hitSet f A)) =
      μ (kacLevel f A n ∩ f^[n] ⁻¹' B) := by
  set E := A ∩ {x | returnTime f A x = ⊤}
  refine le_antisymm (measure_mono (inter_subset_inter_right _
    (preimage_mono inter_subset_left))) ?_
  calc μ (kacLevel f A n ∩ f^[n] ⁻¹' B)
      ≤ μ ((kacLevel f A n ∩ f^[n] ⁻¹' (B ∩ hitSet f A)) ∪ E) := by
        refine measure_mono fun x ⟨⟨hxA, hxav⟩, hxB⟩ => ?_
        by_cases hhit : f^[n] x ∈ hitSet f A
        · exact Or.inl ⟨⟨hxA, hxav⟩, hxB, hhit⟩
        · refine Or.inr ⟨hxA, returnTime_eq_top_iff.2 fun j hj => ?_⟩
          rcases lt_or_ge j n with hjn | hjn
          · exact hxav j hjn (by rwa [← Function.iterate_succ_apply])
          · refine hhit (mem_iUnion.2 ⟨j + 1 - n, ?_⟩)
            rwa [mem_preimage, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    _ ≤ μ (kacLevel f A n ∩ f^[n] ⁻¹' (B ∩ hitSet f A)) + μ E :=
        measure_union_le _ _
    _ = μ (kacLevel f A n ∩ f^[n] ⁻¹' (B ∩ hitSet f A)) := by
        rw [measure_inter_returnTime_eq_top hf hA, add_zero]

/-- The tower formula for a measurable set `B` of points that visit `A`. -/
theorem tsum_measure_kacLevel_inter_of_subset [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ hitSet f A) :
    ∑' n, μ (kacLevel f A n ∩ f^[n] ⁻¹' B) = μ B := by
  have hfm := hf.measurable
  set T : ℕ → Set X := fun n => kacLevel f A n ∩ f^[n] ⁻¹' B
  set Y : ℕ → Set X := fun n => avoidSet f A (n + 1) ∩ f^[n] ⁻¹' B
  have hYm : ∀ n, MeasurableSet (Y n) := fun n =>
    (measurableSet_avoidSet hfm hA _).inter (hfm.iterate n hB)
  have hTm : ∀ n, MeasurableSet (T n) := fun n =>
    (measurableSet_kacLevel hfm hA n).inter (hfm.iterate n hB)
  have hstep : ∀ n, μ (Y n) = μ (T (n + 1)) + μ (Y (n + 1)) := fun n => by
    have hset : f ⁻¹' Y n = T (n + 1) ∪ Y (n + 1) := by
      ext x
      simp only [Y, T, kacLevel, avoidSet_succ (n + 1), mem_preimage, mem_inter_iff, mem_union,
        mem_compl_iff, Function.iterate_succ_apply]
      tauto
    have hdisj : Disjoint (T (n + 1)) (Y (n + 1)) := by
      rw [Set.disjoint_left]
      rintro x ⟨⟨hxA, -⟩, -⟩ ⟨hY, -⟩
      exact (avoidSet_succ (f := f) (A := A) (n + 1) ▸ hY).1 hxA
    rw [← hf.measure_preimage (hYm n).nullMeasurableSet, hset, measure_union hdisj (hYm _)]
  have hbase : μ B = μ (T 0) + μ (Y 0) := by
    have hset : B = T 0 ∪ Y 0 := by
      ext x
      simp only [Y, T, kacLevel, avoidSet_succ 0, avoidSet_zero, Function.iterate_zero,
        preimage_univ, inter_univ, preimage_id, mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    have hdisj : Disjoint (T 0) (Y 0) := by
      rw [Set.disjoint_left]
      rintro x ⟨⟨hxA, -⟩, -⟩ ⟨hY, -⟩
      exact (avoidSet_succ (f := f) (A := A) 0 ▸ hY).1 hxA
    conv_lhs => rw [hset]
    exact measure_union hdisj (hYm 0)
  have hpartial : ∀ N, μ B = ∑ k ∈ Finset.range (N + 1), μ (T k) + μ (Y N) := by
    intro N
    induction N with
    | zero => simpa using hbase
    | succ N ih => rw [ih, hstep, Finset.sum_range_succ _ (N + 1), add_assoc]
  -- the remainder tends to zero
  have hS : Tendsto (fun n => μ (avoidSet f A n \ ⋂ m, avoidSet f A m)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun n => avoidSet f A n \ ⋂ m, avoidSet f A m)
      (fun n => ((measurableSet_avoidSet hfm hA n).diff
        (MeasurableSet.iInter fun m => measurableSet_avoidSet hfm hA m)).nullMeasurableSet)
      (fun i j hij => sdiff_subset_sdiff_left (antitone_avoidSet hij))
      ⟨0, measure_ne_top _ _⟩
    rwa [show (⋂ n, avoidSet f A n \ ⋂ m, avoidSet f A m) = ∅ by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      exact (hx 0).2 (mem_iInter.2 fun m => (hx m).1), measure_empty] at this
  have hY0 : Tendsto (fun N => μ (Y N)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hS.comp (tendsto_add_atTop_nat 1)) (fun _ => bot_le) fun N => measure_mono ?_
    rintro x ⟨hxav, hxB⟩
    refine ⟨hxav, fun hx => ?_⟩
    rw [iInter_avoidSet] at hx
    exact hx (by
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hBA hxB)
      exact mem_iUnion.2 ⟨m + N, by rwa [mem_preimage, Function.iterate_add_apply]⟩)
  have hsum : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), μ (T k)) atTop
      (𝓝 (∑' n, μ (T n))) :=
    (ENNReal.tendsto_nat_tsum _).comp (tendsto_add_atTop_nat 1)
  have := hsum.add hY0
  rw [add_zero] at this
  exact tendsto_nhds_unique this (tendsto_const_nhds.congr hpartial)

/-- The tower formula, for an arbitrary measurable set `B`. -/
theorem tsum_measure_kacLevel_inter [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∑' n, μ (kacLevel f A n ∩ f^[n] ⁻¹' B) = μ (B ∩ hitSet f A) := by
  simp_rw [← measure_kacLevel_inter_hitSet hf hA _ B]
  exact tsum_measure_kacLevel_inter_of_subset hf hA
    (hB.inter (measurableSet_hitSet hf.measurable hA)) inter_subset_right

/-- **The Kakutani tower formula.** The levels of the tower over `A`, pushed forward to their
heights, add up to `μ` restricted to the set of points that visit `A`. -/
theorem sum_map_restrict_kacLevel [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) :
    Measure.sum (fun n => (μ.restrict (kacLevel f A n)).map f^[n]) = μ.restrict (hitSet f A) := by
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.restrict_apply hB,
    ← tsum_measure_kacLevel_inter hf hA hB]
  refine tsum_congr fun n => ?_
  rw [Measure.map_apply (hf.measurable.iterate n) hB,
    Measure.restrict_apply (hf.measurable.iterate n hB), inter_comm]

/-- **The Kakutani tower formula**, for integrals. -/
theorem lintegral_hitSet_eq_tsum [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in hitSet f A, g x ∂μ = ∑' n, ∫⁻ x in kacLevel f A n, g (f^[n] x) ∂μ := by
  rw [← sum_map_restrict_kacLevel hf hA, lintegral_sum_measure]
  exact tsum_congr fun n => lintegral_map hg (hf.measurable.iterate n)

/-- The integral of the return time over `A` is the sum of the measures of the tower levels. -/
theorem lintegral_returnTime_eq_tsum (hf : Measurable f) (hA : MeasurableSet A) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = ∑' n, μ (kacLevel f A n) := by
  have hind : ∀ x, (returnTime f A x : ℝ≥0∞) =
      ∑' n, (f ⁻¹' avoidSet f A n).indicator 1 x := fun x => by
    rw [ENat.toENNReal_eq_tsum]
    refine tsum_congr fun n => ?_
    by_cases h : (n : ℕ∞) < returnTime f A x
    · simp only [h, ↓reduceIte]
      rw [indicator_of_mem (show x ∈ f ⁻¹' avoidSet f A n from lt_returnTime_iff.1 h),
        Pi.one_apply]
    · simp only [h, ↓reduceIte]
      rw [indicator_of_notMem (show x ∉ f ⁻¹' avoidSet f A n from
        fun h' => h (lt_returnTime_iff.2 h'))]
  simp_rw [hind]
  rw [lintegral_tsum (f := fun n x => (f ⁻¹' avoidSet f A n).indicator 1 x) fun n =>
    ((measurable_one.indicator (hf (measurableSet_avoidSet hf hA n))).aemeasurable)]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator_one (hf (measurableSet_avoidSet hf hA n)),
    Measure.restrict_apply (hf (measurableSet_avoidSet hf hA n)), inter_comm]
  rfl

/-- **Kac's lemma.** The integral of the return time over `A` is the measure of the set of points
that visit `A`. -/
theorem lintegral_returnTime [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = μ (hitSet f A) := by
  rw [lintegral_returnTime_eq_tsum hf.measurable hA]
  have := tsum_measure_kacLevel_inter hf hA MeasurableSet.univ
  simpa only [preimage_univ, inter_univ, univ_inter] using this

/-- The induced map preserves the measure of subsets of `A`. -/
theorem measure_inter_preimage_inducedMap [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) :
    μ (A ∩ inducedMap f A ⁻¹' B) = μ B := by
  have hfm := hf.measurable
  set P : ℕ → Set X := fun n => kacLevel f A n ∩ f^[n] ⁻¹' (f ⁻¹' B)
  have hPr : ∀ n, ∀ x ∈ P n, returnTime f A x = ((n + 1 : ℕ) : ℕ∞) := fun n x ⟨⟨_, hav⟩, hB'⟩ =>
    returnTime_eq_succ_iff.2 ⟨hav, by
      rw [Function.iterate_succ_apply']; exact hBA hB'⟩
  have hPm : ∀ n, MeasurableSet (P n) := fun n =>
    (measurableSet_kacLevel hfm hA n).inter (hfm.iterate n (hfm hB))
  have hdisj : Pairwise (Function.onFun Disjoint P) := fun n m hnm =>
    Set.disjoint_left.2 fun x hn hm => hnm (by
      have := (hPr n x hn).symm.trans (hPr m x hm)
      exact Nat.succ_injective (by exact_mod_cast this))
  have hsub : ∀ n, P n ⊆ A ∩ inducedMap f A ⁻¹' B := fun n x hx => ⟨hx.1.1, by
    simp only [mem_preimage, inducedMap, hPr n x hx, ENat.toNat_natCast]
    rw [Function.iterate_succ_apply']; exact hx.2⟩
  have hfB : f ⁻¹' B ⊆ hitSet f A := fun x hx => mem_iUnion.2 ⟨1, hBA hx⟩
  have key : ∑' n, μ (P n) = μ B := by
    rw [tsum_measure_kacLevel_inter_of_subset hf hA (hfm hB) hfB,
      hf.measure_preimage hB.nullMeasurableSet]
  rw [← key, ← measure_iUnion hdisj hPm]
  refine le_antisymm ?_ (measure_mono (iUnion_subset hsub))
  calc μ (A ∩ inducedMap f A ⁻¹' B)
      ≤ μ ((⋃ n, P n) ∪ (A ∩ {x | returnTime f A x = ⊤})) := by
        refine measure_mono fun x ⟨hxA, hxB⟩ => ?_
        induction h : returnTime f A x using ENat.recTopCoe with
        | top => exact Or.inr ⟨hxA, h⟩
        | coe k =>
          obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_succ_of_ne_zero (by
            rintro rfl; have := (one_le_returnTime (f := f) (A := A) (x := x)); rw [h] at this
            exact absurd this (by norm_num))
          refine Or.inl (mem_iUnion.2 ⟨n, ⟨hxA, (returnTime_eq_succ_iff.1 h).1⟩, ?_⟩)
          simp only [mem_preimage, inducedMap, h, ENat.toNat_natCast] at hxB
          rw [Function.iterate_succ_apply'] at hxB; exact hxB
    _ ≤ μ (⋃ n, P n) + μ (A ∩ {x | returnTime f A x = ⊤}) := measure_union_le _ _
    _ = μ (⋃ n, P n) := by rw [measure_inter_returnTime_eq_top hf hA, add_zero]

/-- **The induced map preserves `μ` restricted to `A`.** -/
theorem measurePreserving_inducedMap [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) :
    MeasurePreserving (inducedMap f A) (μ.restrict A) (μ.restrict A) := by
  have hm := measurable_inducedMap hf.measurable hA
  refine ⟨hm, Measure.ext fun C hC => ?_⟩
  rw [Measure.map_apply hm hC, Measure.restrict_apply (hm hC), Measure.restrict_apply hC,
    ← measure_inter_preimage_inducedMap hf hA (hC.inter hA) inter_subset_right, inter_comm]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, inducedMap_mem h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

end MeasureTheory

namespace Ergodic

open MeasureTheory

variable [MeasurableSpace X] {μ : Measure X}

/-- For an ergodic map, almost every point visits a set of positive measure. -/
theorem measure_hitSet [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) : μ (hitSet f A) = 1 := by
  have hm := measurableSet_hitSet hf.measurable hA
  rcases hf.ae_empty_or_univ_of_preimage_ae_le hm.nullMeasurableSet
      (ae_of_all _ fun _ hx => preimage_hitSet_subset hx) with h | h
  · exact absurd (measure_mono_null subset_hitSet (measure_congr h |>.trans measure_empty))
      hμA
  · rw [measure_congr h, measure_univ]

/-- **Kac's lemma for an ergodic probability measure:** the mean return time to a set of positive
measure, integrated over the set, is `1`. -/
theorem lintegral_returnTime [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = 1 := by
  rw [MeasureTheory.lintegral_returnTime hf.toMeasurePreserving hA, hf.measure_hitSet hA hμA]

end Ergodic
