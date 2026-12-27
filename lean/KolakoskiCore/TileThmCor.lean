import KolakoskiCore.TileThmPalm
import KolakoskiCore.TargetsCore

/-!
# tile-theorem, the Corollary's last step: empirical limits of `K` lie in `M(X)`

The §3 Corollary ends: "every limit of empirical measures of `K` lies in `M(X)`, so the
frequency of `2` in `K` is `½`". Here:

* `smooth_window`: every window of `K` is smooth (DensityBound Lemma 1);
* `empLimit_smooth`: every weak limit point `ν` of the empirical measures of `K` (on `ℕ → Bool`)
  is carried by the one-sided smooth sequences;
* `natExt_mem_MX`: its natural extension (Foundations library, two-sided) lies in `M(X)` and has the
  same frequency of `2`;
* `keane_of_MX_half`: if every `μ ∈ M(X)` has `μ[2] = ½` then Keane holds (`Kol.Tgt.Keane`);
* `keane_of_tile_criterion`: the Corollary in full, from (N) and `liminf F_j/1.49992ʲ = 0`.
-/

namespace Kol.TT

open Kol List MeasureTheory Filter Topology Set SymbolicDynamics

/-- `K` as a one-sided sequence (`true` = `2`). -/
def kx : ℕ → Bool := Kol.k

/-- One-sided words of length `n` that are not smooth. -/
def badW (n : ℕ) : Set (Fin n → Bool) := {w | ¬ DB.Smooth (List.ofFn w)}

lemma ofFn_k (a n : ℕ) : List.ofFn (fun i : Fin n => Kol.k (a + i)) = seg a (a + n) := by
  induction n with
  | zero => simp [seg, length_pre]
  | succ n ih =>
      rw [List.ofFn_succ_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, ← add_assoc, seg, seg, pre_succ,
        List.drop_append_of_le_length (by rw [length_pre]; omega)]

/-- Every window of `K` is smooth. -/
lemma smooth_window (a n : ℕ) : DB.Smooth (List.ofFn fun i : Fin n => Kol.k (a + i)) := by
  rw [ofFn_k]; exact DB.smooth_seg _ _

lemma orbit_not_bad (n m : ℕ) : OneSided.shift^[m] kx ∉ OneSided.initSeg n ⁻¹' badW n := by
  have e : OneSided.initSeg n (OneSided.shift^[m] kx) = fun i : Fin n => Kol.k (m + i) :=
    funext fun i => by
      simp only [OneSided.initSeg, TwoSided.oneSided_shift_iterate_apply, kx, add_comm]
  simp only [mem_preimage, badW, Set.mem_ofPred_eq, not_not, e]
  exact smooth_window m n

lemma isClopen_bad (n : ℕ) : IsClopen (OneSided.initSeg n ⁻¹' badW n : Set (ℕ → Bool)) :=
  (isClopen_discrete (badW n)).preimage (continuous_pi fun i => continuous_apply (i : ℕ))

lemma empiricalMeasure_bad (n N : ℕ) :
    empiricalMeasure OneSided.shift kx N (OneSided.initSeg n ⁻¹' badW n) = 0 := by
  have hm : MeasurableSet (OneSided.initSeg n ⁻¹' badW n : Set (ℕ → Bool)) :=
    OneSided.measurableSet_initSeg_preimage _
  simp [empiricalMeasure, birkhoffAverage, birkhoffSum, Measure.dirac_apply' _ hm,
    Set.indicator_of_notMem (orbit_not_bad n _)]

/-- Every weak limit point of the empirical measures of `K` gives the non-smooth words measure
zero. -/
lemma empLimit_smooth {ν : ProbabilityMeasure (ℕ → Bool)}
    (hν : MapClusterPt ν atTop
      fun N => (empiricalMeasure OneSided.shift kx N).toProbabilityMeasure)
    (n : ℕ) : (ν : Measure (ℕ → Bool)) (OneSided.initSeg n ⁻¹' badW n) = 0 := by
  obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
  have h1 := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hUν (isClopen_bad n)
  have h2 : Tendsto (fun N => (empiricalMeasure OneSided.shift kx N).toProbabilityMeasure
      (OneSided.initSeg n ⁻¹' badW n)) (U : Filter ℕ) (𝓝 0) := by
    refine tendsto_const_nhds.congr fun N => ?_
    refine (ENNReal.coe_eq_zero.mp ?_).symm
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      Measure.coe_toProbabilityMeasure, empiricalMeasure_bad]
  have := tendsto_nhds_unique h1 h2
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, this, ENNReal.coe_zero]

/-- The natural extension of a weak limit point of the empirical measures of `K` lies in `M(X)`
and gives `2` the same frequency. -/
lemma natExt_mem_MX {ν : ProbabilityMeasure (ℕ → Bool)}
    (hν : MapClusterPt ν atTop
      fun N => (empiricalMeasure OneSided.shift kx N).toProbabilityMeasure) :
    ∃ μ ∈ MX, freq μ = (ν : Measure (ℕ → Bool)).real {y | y 0 = true} := by
  have hinv := OneSided.measurePreserving_shift_of_mapClusterPt kx hν
  obtain ⟨μ, ⟨hμp, hμs, hμm⟩, -⟩ := TwoSided.existsUnique_natExt (ν : Measure (ℕ → Bool)) hinv
  have hcyl : ∀ (a : ℤ) (n : ℕ) (w : Fin n → Bool),
      μ (TwoSided.segCylinder a w) = (ν : Measure (ℕ → Bool)) (OneSided.wordCylinder w) := by
    intro a n w
    rw [TwoSided.measure_segCylinder_of_measurePreserving hμs, ← hμm,
      Measure.map_apply TwoSided.measurable_toOneSided (OneSided.measurableSet_wordCylinder w),
      TwoSided.toOneSided_preimage_wordCylinder]
  refine ⟨μ, ⟨hμp, hμs, ?_⟩, ?_⟩
  · have e : Xsᶜ = ⋃ (a : ℤ) (n : ℕ), TwoSided.seg a n ⁻¹' badW n := by
      ext x; simp only [Xs, badW, mem_compl_iff, Set.mem_ofPred_eq, not_forall, mem_iUnion,
        mem_preimage]; rfl
    rw [e]
    refine measure_iUnion_null fun a => measure_iUnion_null fun n => ?_
    rw [TwoSided.measure_seg_preimage]
    simp_rw [hcyl]
    rw [← OneSided.measure_initSeg_preimage]
    exact empLimit_smooth hν n
  · rw [freq, ← hμm, map_measureReal_apply TwoSided.measurable_toOneSided
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    rfl

/-- The indicator of the letter `2` at position `0`, as a bounded continuous function. -/
noncomputable def g2 : BoundedContinuousFunction (ℕ → Bool) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y => if y 0 then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
        (continuous_apply 0)⟩

lemma g2_eq : (g2 : (ℕ → Bool) → ℝ) = {y : ℕ → Bool | y 0 = true}.indicator 1 := by
  funext y; simp only [g2, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
  by_cases h : y 0 <;> simp [h, Set.indicator]

lemma birkhoffSum_g2 (n : ℕ) :
    birkhoffSum OneSided.shift (g2 : (ℕ → Bool) → ℝ) n kx = ((pre n).count true : ℝ) := by
  induction n with
  | zero => simp [birkhoffSum, pre]
  | succ n ih =>
      rw [birkhoffSum, Finset.sum_range_succ, ← birkhoffSum, ih, pre_succ, List.count_append]
      simp only [g2_eq, Set.indicator, Set.mem_ofPred_eq, TwoSided.oneSided_shift_iterate_apply,
        zero_add, kx, Pi.one_apply]
      cases Kol.k n <;> simp

/-- **The Corollary's last step.** If every shift-invariant probability measure on the smooth
sequences gives `2` frequency `½`, then so does `K`: Keane's conjecture holds. -/
theorem keane_of_MX_half (h : ∀ μ ∈ MX, freq μ = 1 / 2) : Kol.Tgt.Keane := by
  have hB := tendsto_birkhoffAverage_of_forall_mapClusterPt OneSided.shift kx g2 (1 / 2)
    fun ν hν => by
      obtain ⟨μ, hμ, hf⟩ := natExt_mem_MX hν
      rw [g2_eq, integral_indicator_one (measurableSet_eq_fun (measurable_pi_apply 0)
        measurable_const), ← hf, h μ hμ]
  have hA : Tendsto (fun N : ℕ => ((pre N).count true : ℝ) / N) atTop (𝓝 (1 / 2)) := by
    refine hB.congr fun N => ?_
    rw [birkhoffAverage, birkhoffSum_g2, smul_eq_mul, div_eq_inv_mul]
  have hC : Tendsto (fun N : ℕ => 2 * (((pre N).count true : ℝ) / N) - 1) atTop (𝓝 0) := by
    have := (hA.const_mul 2).sub_const 1
    norm_num at this; exact this
  refine hC.congr' (eventually_ge_atTop 1 |>.mono fun N hN => ?_)
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [Kol.Tgt.Sdisc]; push_cast
  field_simp

/-- **tile-theorem, §3 Corollary, in full.** Given the imported bound (N) `ĝ ≤ 0.00008` and the
criterion `liminf F_j/1.49992ʲ = 0`, the density of `2`s in `K` is `½`. -/
theorem keane_of_tile_criterion (F : ℕ → ℤ) (hF : ∀ j, IsF j (F j))
    (hN : ghat ≤ 8 / 100000)
    (hlim : ∀ ε > 0, ∀ J, ∃ j ≥ J, (F j : ℝ) < ε * (149992 / 100000) ^ j) : Kol.Tgt.Keane :=
  keane_of_MX_half fun _ hμ => freq_eq_half_of_criterion F hF hN hlim hμ

end Kol.TT

