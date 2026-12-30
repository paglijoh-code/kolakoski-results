import KcCor

/-! `results/measures/keane-criteria`, Corollary 9: unique ergodicity in terms of the numbers of
occurrences of a word and of its mirror image in long smooth words. -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ.Ray Kol.Aer Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.FL (Gd nuP)
open scoped ENNReal
variable {x y z : ℤ → Bool} {μ ξ η : Measure (ℤ → Bool)} {u w : List Bool}

/-- The number of occurrences of `w` in `u`. -/
def Nc (w u : List Bool) : ℕ :=
  ((Finset.range (u.length+1-w.length)).filter fun i => (u.drop i).take w.length = w).card

lemma wd_cut (x : ℤ → Bool) {i l n : ℕ} (h : i+l ≤ n) : ((wd x 0 n).drop i).take l = wd x i l := by
  refine List.ext_getElem (by simp only [List.length_take, List.length_drop, length_wd]; omega)
    fun j h1 h2 => ?_
  simp [wd]

lemma Nc_wd (w : List Bool) (x : ℤ → Bool) (n : ℕ) : Nc w (wd x 0 n) =
    ((Finset.range (n+1-w.length)).filter fun i : ℕ => wd x i w.length = w).card := by
  rw [Nc, length_wd]
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [wd_cut x (by have := Finset.mem_range.1 hi; omega)]

/-- The empirical law of the first `L` shifts. -/
noncomputable def emq (x : ℤ → Bool) (L : ℕ) : Measure (ℤ → Bool) :=
  (L : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range L, Measure.dirac (zsh (i : ℤ) x)

lemma emq_prob (x : ℤ → Bool) {L : ℕ} (hL : 1 ≤ L) : IsProbabilityMeasure (emq x L) := by
  refine ⟨?_⟩
  have : (L : ℝ≥0∞) ≠ 0 := by simp; omega
  simp [emq, ENNReal.inv_mul_cancel this (ENNReal.natCast_ne_top _)]

lemma emq_int (x : ℤ → Bool) (L : ℕ) (f : BoundedContinuousFunction (ℤ → Bool) ℝ) :
    ∫ y, f y ∂(emq x L) = (∑ i ∈ Finset.range L, f (zsh (i : ℤ) x))/L := by
  rw [emq, integral_smul_measure, integral_finsetSum_measure fun t _ => f.integrable _]
  simp [integral_dirac, div_eq_inv_mul]

lemma emq_Xs (hx : x ∈ Xs) (L : ℕ) : emq x L Xsᶜ = 0 := by
  rw [emq, smul_apply, sum_apply, Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [Measure.dirac_apply' _ measurableSet_Xs.compl, indicator_of_notMem]
  exact fun h => h (zsh_mem_Xs hx _)

lemma clopen_cy (w : List Bool) : IsClopen (cy w) := OM.isClosed_wd 0 w.length (· = w)

/-- The indicator of a cylinder. -/
noncomputable def idc (w : List Bool) : BoundedContinuousFunction (ℤ → Bool) ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨_, (clopen_cy w).continuous_indicator (continuous_const (y := (1:ℝ)))⟩

lemma emq_cy (w : List Bool) (x : ℤ → Bool) (L : ℕ) : ∫ y, idc w y ∂(emq x L) =
    (((Finset.range L).filter fun i : ℕ => wd x i w.length = w).card : ℝ)/L := by
  rw [emq_int, count_eq]; rfl

/-- Empirical laws of longer and longer windows of points of `X` have a limit in `MX` along a
subsequence, tested on clopen sets. -/
theorem empirical_clopen (x : ℕ → ℤ → Bool) (hx : ∀ j, x j ∈ Xs) (L : ℕ → ℕ) (h1 : ∀ j, 1 ≤ L j)
    (hL : Tendsto L atTop atTop) : ∃ μ ∈ MX, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ C, IsClopen C → Tendsto (fun j =>
      (∑ i ∈ Finset.range (L (φ j)), C.indicator (fun _ => (1:ℝ)) (zsh (i : ℤ) (x (φ j))))/L (φ j))
        atTop (𝓝 (μ.real C)) := by
  let ν : ℕ → ProbabilityMeasure (ℤ → Bool) := fun j => ⟨emq (x j) (L j), emq_prob _ (h1 j)⟩
  obtain ⟨m, -, φ, hφ, hm⟩ :=
    (isCompact_univ (X := ProbabilityMeasure (ℤ → Bool))).isSeqCompact (x := ν) fun _ => trivial
  have T := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hm
  have inv : MeasurePreserving (zsh 1) (m : Measure (ℤ → Bool)) m := by
    refine ⟨measurable_zsh 1, ?_⟩
    have := mapP' (measurable_zsh 1) (m : Measure (ℤ → Bool))
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_zsh 1).aemeasurable f.continuous.aestronglyMeasurable]
    let g := f.compContinuous ⟨zsh 1, OM.continuous_zsh 1⟩
    have d := (T g).sub (T f)
    have z : Tendsto (fun j => ∫ y, g y ∂(ν (φ j) : Measure (ℤ → Bool))-
        ∫ y, f y ∂(ν (φ j) : Measure (ℤ → Bool))) atTop (𝓝 0) := by
      have small : Tendsto (fun j => 2*‖f‖/(L (φ j) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (hL.comp hφ.tendsto_atTop))
      refine squeeze_zero_norm (fun j => ?_) small
      change ‖∫ y, g y ∂(emq _ _)-∫ y, f y ∂(emq _ _)‖ ≤ _
      rw [emq_int, emq_int, ← sub_div, ← Finset.sum_sub_distrib]
      have e : ∀ i ∈ Finset.range (L (φ j)), g (zsh (i : ℤ) (x (φ j)))-f (zsh (i : ℤ) (x (φ j))) =
          (fun i : ℕ => f (zsh (i : ℤ) (x (φ j)))) (i+1)-
            (fun i : ℕ => f (zsh (i : ℤ) (x (φ j)))) i := by
        intro i _
        change f (zsh 1 (zsh _ _))-_ = f _-_
        rw [zsh_zsh]
        congr 3; push_cast; ring
      rw [(Finset.sum_congr rfl e).trans (Finset.sum_range_sub _ _), norm_div, Real.norm_natCast]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [two_mul]; exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
    exact sub_eq_zero.1 (tendsto_nhds_unique d z)
  have cl : (m : Measure (ℤ → Bool)) Xsᶜ = 0 := by
    have o := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hm DZ.isClosed_Xs.isOpen_compl
    refine le_antisymm (o.trans ?_) bot_le
    have : (fun j => ((ν ∘ φ) j : Measure (ℤ → Bool)) Xsᶜ) = fun _ => 0 :=
      funext fun j => emq_Xs (hx _) _
    rw [this, liminf_const]
  refine ⟨m, ⟨inferInstance, inv, cl⟩, φ, hφ, fun C hC => ?_⟩
  let f : BoundedContinuousFunction (ℤ → Bool) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_, hC.continuous_indicator (continuous_const (y := (1:ℝ)))⟩
  have a := T f
  have b : ∫ y, f y ∂(m : Measure (ℤ → Bool)) = (m : Measure (ℤ → Bool)).real C := by
    change ∫ y, C.indicator (fun _ => (1:ℝ)) y ∂(m : Measure (ℤ → Bool)) = _
    rw [integral_indicator_const _ hC.isOpen.measurableSet, smul_eq_mul, mul_one]
  rw [b] at a
  exact a.congr fun j => emq_int _ _ _

/-- The same for words: frequencies converge along a subsequence. -/
theorem empirical (x : ℕ → ℤ → Bool) (hx : ∀ j, x j ∈ Xs) (L : ℕ → ℕ) (h1 : ∀ j, 1 ≤ L j)
    (hL : Tendsto L atTop atTop) : ∃ μ ∈ MX, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ w, Tendsto (fun j =>
      (((Finset.range (L (φ j))).filter fun i : ℕ => wd (x (φ j)) i w.length = w).card : ℝ)/L (φ j))
        atTop (𝓝 (μ.real (cy w))) := by
  obtain ⟨μ,h,φ,hφ,t⟩ := empirical_clopen x hx L h1 hL
  refine ⟨μ,h,φ,hφ,fun w => (t _ (clopen_cy w)).congr fun j => ?_⟩
  rw [count_eq]

lemma mean_Nc (hξ : ξ ∈ MX) (w : List Bool) (n : ℕ) :
    Integrable (fun x => (Nc w (wd x 0 n) : ℝ)) ξ ∧
      ∫ x, (Nc w (wd x 0 n) : ℝ) ∂ξ = (n+1-w.length : ℕ)*ξ.real (cy w) := by
  have := MX.prob hξ
  have i (j : ℕ) : Integrable (fun x => (cy w).indicator (fun _ => (1:ℝ)) (zsh j x)) ξ :=
    (mp_zsh hξ j).integrable_comp_of_integrable ((integrable_const 1).indicator (meas_cy w))
  have v (j : ℕ) : ∫ x, (cy w).indicator (fun _ => (1:ℝ)) (zsh j x) ∂ξ = ξ.real (cy w) := by
    have e : (fun x => (cy w).indicator (fun _ => (1:ℝ)) (zsh j x)) =
        (zsh (j : ℤ) ⁻¹' cy w).indicator fun _ => (1:ℝ) := rfl
    rw [e, integral_indicator_const _ (measurable_zsh _ (meas_cy w)), smul_eq_mul, mul_one,
      (mp_zsh hξ j).measureReal_preimage (meas_cy w).nullMeasurableSet]
  simp only [Nc_wd, count_eq]
  refine ⟨integrable_finsetSum _ fun j _ => i j, ?_⟩
  rw [integral_finsetSum _ fun j _ => i j, Finset.sum_congr rfl fun j _ => v j, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

/-- **Corollary 9 (combinatorial form).** `X` is uniquely ergodic exactly when, for every word `w`,
the numbers of occurrences of `w` and of its mirror image in a smooth word of length `N` differ by
`o(N)`, uniformly in the smooth word. -/
theorem corollary9 : UE ↔ ∀ w : List Bool, ∀ ε > (0:ℝ), ∃ N₀ : ℕ, ∀ u, DB.Smooth u → N₀ ≤ u.length →
    |(Nc w u : ℝ)-Nc w.reverse u| ≤ ε*u.length := by
  constructor
  · intro h w ε e0
    by_contra c
    push Not at c
    choose u hu hl hb using fun j : ℕ => c (j+w.length)
    have p (j : ℕ) : ∃ x ∈ Xs, wd x 0 (u j).length = u j := by
      obtain ⟨x, hx, a, e⟩ := DZ.mem_Lg_Xs.2 (hu j)
      exact ⟨zsh a x, zsh_mem_Xs hx a, by rw [wd_zsh, zero_add]; exact e⟩
    choose x hx hw using p
    obtain ⟨μ, hμ, φ, hφ, t⟩ := empirical x hx (fun j => (u j).length+1-w.length)
      (fun j => by have := hl j; omega)
      (tendsto_atTop_mono (fun j => by have := hl j; change j ≤ _; omega) tendsto_id)
    have r : μ.real (cy w) = μ.real (cy w.reverse) := (rev_iff hμ).1 (theorem8.1 h μ hμ) w
    have d := ((t w).sub (t w.reverse)).abs
    rw [r, sub_self, abs_zero] at d
    obtain ⟨j, s⟩ := (d.eventually (gt_mem_nhds e0)).exists
    have n1 := Nc_wd w (x (φ j)) (u (φ j)).length
    have n2 := Nc_wd w.reverse (x (φ j)) (u (φ j)).length
    rw [hw] at n1 n2
    rw [List.length_reverse] at n2
    rw [← n1, List.length_reverse, ← n2, ← sub_div, abs_div, Nat.abs_cast] at s
    have L0 : (0:ℝ) < ((u (φ j)).length+1-w.length : ℕ) := by
      have := hl (φ j); exact_mod_cast (by omega : 0 < (u (φ j)).length+1-w.length)
    rw [div_lt_iff₀ L0] at s
    have b := hb (φ j)
    by_cases w0 : w.length = 0
    · have : w = [] := List.eq_nil_of_length_eq_zero w0
      rw [this, List.reverse_nil, sub_self, abs_zero] at b
      exact absurd b (not_lt.2 (by positivity))
    · have q : (((u (φ j)).length+1-w.length : ℕ) : ℝ) ≤ (u (φ j)).length := by
        exact_mod_cast (by omega : (u (φ j)).length+1-w.length ≤ (u (φ j)).length)
      nlinarith [mul_le_mul_of_nonneg_left q e0.le]
  · intro h
    refine theorem8.2 fun μ hμ => (rev_iff hμ).2 fun w => ?_
    have := MX.prob hμ
    refine eq_of_abs_sub_le_all fun ε e0 => ?_
    obtain ⟨N, hN⟩ := h w (ε/2) (half_pos e0)
    set n := N+2*w.length
    obtain ⟨i1, m1⟩ := mean_Nc hμ w n
    obtain ⟨i2, m2⟩ := mean_Nc hμ w.reverse n
    rw [List.length_reverse] at m2
    have b : |∫ x, ((Nc w (wd x 0 n) : ℝ)-Nc w.reverse (wd x 0 n)) ∂μ| ≤ ε/2*n := by
      have k := norm_integral_le_of_norm_le_const (μ := μ) (C := ε/2*n)
        (f := fun x => (Nc w (wd x 0 n) : ℝ)-Nc w.reverse (wd x 0 n)) (by
          filter_upwards [ae_Xs hμ] with x hx
          have := hN (wd x 0 n) (hx 0 n) (by rw [length_wd]; omega)
          rwa [length_wd] at this)
      rwa [probReal_univ, mul_one] at k
    rw [integral_sub i1 i2, m1, m2, ← mul_sub, abs_mul, Nat.abs_cast] at b
    have c : (n:ℝ)+1 ≤ 2*((n+1-w.length : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n+1 ≤ 2*(n+1-w.length))
    set D := |μ.real (cy w)-μ.real (cy w.reverse)|
    have D0 : 0 ≤ D := abs_nonneg _
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
    by_contra z
    push Not at z
    nlinarith [mul_le_mul_of_nonneg_right c D0, mul_lt_mul_of_pos_left z (by linarith : (0:ℝ) < n+1)]

end Kol.Kc
