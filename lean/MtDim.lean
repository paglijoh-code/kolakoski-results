import MtInt
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.PiNat

/-!
# structure/matched-counts, §4: Hausdorff dimension in the space of histories

The metric is 2^{-(length of the common prefix)}. Two tools: coverings by few cylinders bound the dimension from
above, a measure with small cylinders bounds it from below.
-/

namespace Kol.Mt
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open DZ.Ray (R Agr)
open scoped Kol.Ca

/-- The metric 2^{-(length of the common prefix)} on histories. -/
@[instance_reducible]
noncomputable def hm : MetricSpace R := PiNat.metricSpaceOfDiscreteUniformity (E := fun _ => Bool) fun _ => rfl

/-- The Hausdorff dimension of a set of histories, for the metric `hm`. -/
noncomputable def hdim (A : Set R) : ℝ≥0∞ := @dimH R (@MetricSpace.toEMetricSpace R hm) A

/-- The distance, as the note states it: 2^{-n}, where n is the first index at which x and y differ. -/
lemma hm_dist {x y : R} {n : ℕ} (h : ∀ i < n, x i = y i) (h' : x n ≠ y n) :
    hm.dist x y = (1/2)^n := by
  have ne : x ≠ y := fun e => h' (congrFun e n)
  have e : PiNat.firstDiff x y = n := by
    refine le_antisymm (not_lt.1 fun q => h' (PiNat.apply_eq_of_lt_firstDiff q)) (not_lt.1 fun q => ?_)
    exact PiNat.apply_firstDiff_ne ne (h _ q)
  exact (PiNat.dist_eq_of_ne ne).trans (by rw [e])

section
attribute [local instance] hm

lemma dist_le_iff {x y : R} {n : ℕ} : dist y x ≤ (1/2:ℝ)^n ↔ ρ n y = ρ n x := by
  rw [pre_eq]
  exact (PiNat.mem_cylinder_iff_dist_le (E := fun _ => Bool)).symm

lemma half_e (n : ℕ) : ENNReal.ofReal ((1/2:ℝ)^n) = (2⁻¹:ℝ≥0∞)^n := by
  rw [ENNReal.ofReal_pow (by norm_num),one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]; simp

lemma edist_le_iff {x y : R} {n : ℕ} : edist y x ≤ (2⁻¹:ℝ≥0∞)^n ↔ ρ n y = ρ n x := by
  rw [← half_e,edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity),dist_le_iff]

lemma diam_Cl (v : List Bool) : Metric.ediam (Cl v) ≤ (2⁻¹:ℝ≥0∞)^v.length :=
  Metric.ediam_le fun _ hx _ hy => edist_le_iff.2 (hx.trans hy.symm)

lemma borel_R : BorelSpace R := inferInstanceAs (@BorelSpace (ℕ → Bool) Pi.topologicalSpace _)

lemma half_pow (n : ℕ) {D : ℝ} : ((2⁻¹:ℝ≥0∞)^n)^D = ENNReal.ofReal (Real.exp (-(n*(D*Real.log 2)))) := by
  rw [← half_e,ENNReal.ofReal_rpow_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),Real.log_pow,
    one_div,Real.log_inv]
  congr 2; ring

/-- Coverings: if A is covered, for infinitely many n, by at most K·e^{nDlog 2} cylinders of depth n, then the
dimension is at most D. -/
theorem dim_up {A : Set R} {D K : ℝ} (hD : 0 ≤ D) (V : ℕ → Finset (List Bool))
    (hV : ∀ᶠ n in atTop, (∀ v ∈ V n, v.length = n) ∧ (∀ x ∈ A, ρ n x ∈ V n) ∧
      ((V n).card:ℝ) ≤ K*Real.exp (n*(D*Real.log 2))) : hdim A ≤ ENNReal.ofReal D := by
  have := borel_R
  refine dimH_le_of_hausdorffMeasure_ne_top (d := D.toNNReal) (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K)) ?_)
  have r0 : Tendsto (fun n : ℕ => (2⁻¹:ℝ≥0∞)^n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  refine (Measure.hausdorffMeasure_le_liminf_sum (D.toNNReal:ℝ) A _ r0 (fun n (i : V n) => Cl i.1) ?_ ?_).trans ?_
  · filter_upwards [hV] with n h i
    exact (diam_Cl _).trans (by rw [h.1 _ i.2])
  · filter_upwards [hV] with n h x hx
    refine mem_iUnion.2 ⟨⟨_,h.2.1 x hx⟩,?_⟩
    change ρ (ρ n x).length x = ρ n x
    rw [DZ.Ray.length_pre]
  · refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
    obtain ⟨n,h1,h2⟩ := (hc.and hV).exists
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ hD]
    calc ∑ i : V n, Metric.ediam (Cl i.1)^D ≤ ∑ _i : V n, ENNReal.ofReal (Real.exp (-(n*(D*Real.log 2)))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← half_pow]
          exact ENNReal.rpow_le_rpow ((diam_Cl _).trans (by rw [h2.1 _ i.2])) hD
      _ = ENNReal.ofReal ((V n).card*Real.exp (-(n*(D*Real.log 2)))) := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal K := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right h2.2.2 (Real.exp_pos (-(n*(D*Real.log 2)))).le
          rwa [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at this

/-- Mass distribution: a finite measure positive on B whose cylinders at points of B, from depth N on, have mass at
most e^{-nDlog 2}. -/
theorem dim_low {B : Set R} (hB : MeasurableSet B) (m : Measure R) (pos : m B ≠ 0) {D : ℝ} (hD : 0 < D) (N : ℕ)
    (h : ∀ x ∈ B, ∀ n, N ≤ n → m (Cl (ρ n x)) ≤ ENNReal.ofReal (Real.exp (-(n*(D*Real.log 2))))) :
    ENNReal.ofReal D ≤ hdim B := by
  have := borel_R
  refine le_dimH_of_hausdorffMeasure_ne_zero (d := D.toNNReal) fun z => pos ?_
  have key : m.restrict B ≤ Measure.hausdorffMeasure (D.toNNReal:ℝ) := by
    refine Measure.le_hausdorffMeasure _ _ ((2⁻¹:ℝ≥0∞)^N) (by simp [pos_iff_ne_zero]) fun s hs => ?_
    rw [Real.coe_toNNReal _ hD.le,Measure.restrict_apply' hB]
    rcases (s ∩ B).eq_empty_or_nonempty with e | ⟨x,xs,xB⟩
    · rw [e,measure_empty]; exact bot_le
    have near (n : ℕ) (hn : Metric.ediam s ≤ (2⁻¹:ℝ≥0∞)^n) : s ⊆ Cl (ρ n x) := fun y hy => by
      change ρ (ρ n x).length y = ρ n x
      rw [DZ.Ray.length_pre]
      exact edist_le_iff.1 ((Metric.edist_le_ediam_of_mem hy xs).trans hn)
    have bd (n : ℕ) (hn : N ≤ n) (hs : s ⊆ Cl (ρ n x)) : m (s ∩ B) ≤ ((2⁻¹:ℝ≥0∞)^n)^D := by
      rw [half_pow]
      exact (measure_mono (inter_subset_left.trans hs)).trans (h x xB n hn)
    by_cases q : ∀ n, s ⊆ Cl (ρ n x)
    · have t : Tendsto (fun n : ℕ => ((2⁻¹:ℝ≥0∞)^n)^D) atTop (𝓝 0) := by
        have := (ENNReal.continuous_rpow_const (y := D)).tendsto (0:ℝ≥0∞)
        rw [ENNReal.zero_rpow_of_pos hD] at this
        exact this.comp (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp))
      refine (le_of_tendsto_of_tendsto tendsto_const_nhds t ?_).trans bot_le
      filter_upwards [eventually_ge_atTop N] with n hn using bd n hn (q n)
    · push Not at q
      classical
      set n := Nat.find q with hn
      have n0 : N < n := by
        by_contra c
        exact Nat.find_spec q (near _ (hs.trans (pow_le_pow_of_le_one bot_le (by simp) (not_lt.1 c))))
      obtain ⟨k,hk⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
      have k1 : s ⊆ Cl (ρ k x) := not_not.1 (Nat.find_min q (by omega : k < n))
      refine (bd k (by omega) k1).trans (ENNReal.rpow_le_rpow ?_ hD.le)
      obtain ⟨y,ys,hy⟩ := not_subset.1 (Nat.find_spec q)
      rw [← hn,hk] at hy
      refine le_trans ?_ (Metric.edist_le_ediam_of_mem ys xs)
      have y1 : ρ k y = ρ k x := by
        have := k1 ys
        change ρ (ρ k x).length y = ρ k x at this
        rwa [DZ.Ray.length_pre] at this
      have y2 : y k ≠ x k := fun e => hy (by
        change ρ (ρ (k+1) x).length y = ρ (k+1) x
        rw [DZ.Ray.length_pre,DZ.Ray.pre_succ,DZ.Ray.pre_succ,y1,e])
      rw [edist_dist,← half_e]
      exact ENNReal.ofReal_le_ofReal (hm_dist (pre_eq.1 y1) y2).ge
  have := key B
  rwa [Measure.restrict_apply_self,z,nonpos_iff_eq_zero] at this

lemma dim_mono {A B : Set R} (h : A ⊆ B) : hdim A ≤ hdim B := dimH_mono h
lemma dim_iUnion (A : ℕ → Set R) : hdim (⋃ i, A i) = ⨆ i, hdim (A i) := dimH_iUnion A

end
#print axioms dim_up
#print axioms dim_low
end Kol.Mt
