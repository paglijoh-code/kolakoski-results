import KolakoskiCore.DZMark2
import Foundations.Dynamics.Ergodic.Birkhoff
import Foundations.Dynamics.Ergodic.Decomposition

/-!
# dekking-zero-one §10.10: Theorem 19(b)

A probability on rays which is invariant under the shift and under `w ↦ σ^{k(w)} w` is a mixture
of i.i.d. laws. (Only `k < ∞` almost surely is used, not `E k < ∞`.) A law as in Theorem 19(a) which is
shift invariant is i.i.d.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

/-- The i.i.d. mass of a word when a letter is `2` with probability `p`. -/
def iw (p : ℝ) (v : List Bool) : ℝ := (v.map fun b => if b then p else 1 - p).prod

/-- `ν` is the i.i.d. law with parameter `p`. -/
def Iid (ν : Measure R) (p : ℝ) : Prop := ∀ v, ws ν v = iw p v

lemma iw_app (p : ℝ) (u v : List Bool) : iw p (u ++ v) = iw p u * iw p v := by simp [iw]

lemma iw_single (p : ℝ) (b : Bool) : iw p [b] = if b then p else 1 - p := by simp [iw]

lemma mul_le_one' {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

lemma measurable_tl : Measurable tl := by simpa using measurable_tl_iter 1

/-- Averages against an invariant function. -/
lemma integral_inv_avg {μ : Measure R} [IsProbabilityMeasure μ] {T : R → R}
    (hT : MeasurePreserving T μ μ) {h F U : R → ℝ} (hh : Measurable h) (hF : Measurable F)
    (hF1 : ∀ w, |F w| ≤ 1) (hh1 : ∀ᵐ w ∂μ, |h w| ≤ 1) (hinv : ∀ᵐ w ∂μ, h (T w) = h w)
    (hU : ∀ᵐ w ∂μ, Tendsto (fun n => birkhoffAverage ℝ T F n w) atTop (𝓝 (U w))) :
    ∫ w, h w * F w ∂μ = ∫ w, h w * U w ∂μ := by
  have hi : ∀ i : ℕ, ∀ᵐ w ∂μ, h (T^[i] w) = h w := fun i => by
    induction i with
    | zero => exact ae_of_all _ fun _ => rfl
    | succ i ih =>
      filter_upwards [ih, (hT.iterate i).quasiMeasurePreserving.ae hinv] with w h1 h2
      rw [Function.iterate_succ_apply', h2, h1]
  have hFi : ∀ i : ℕ, Measurable fun w => F (T^[i] w) := fun i =>
    hF.comp (hT.measurable.iterate i)
  have hint : ∀ i : ℕ, Integrable (fun w => h w * F (T^[i] w)) μ := fun i =>
    Integrable.of_bound (hh.mul (hFi i)).aestronglyMeasurable 1 (by
      filter_upwards [hh1] with w h1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one' h1 (abs_nonneg _) (hF1 _))
  have he : ∀ i : ℕ, ∫ w, h w * F (T^[i] w) ∂μ = ∫ w, h w * F w ∂μ := fun i => by
    calc _ = ∫ w, (fun x => h x * F x) (T^[i] w) ∂μ :=
          integral_congr_ae (by filter_upwards [hi i] with w h1; simp only [h1])
      _ = ∫ x, h x * F x ∂(μ.map T^[i]) :=
          (integral_map (hT.iterate i).measurable.aemeasurable
            (hh.mul hF).aestronglyMeasurable).symm
      _ = _ := by rw [(hT.iterate i).map_eq]
  have hA : ∀ n w, |birkhoffAverage ℝ T F n w| ≤ 1 := fun n w => by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
    have h1 : |∑ i ∈ Finset.range n, F (T^[i] w)| ≤ n := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) => hF1 (T^[i] w)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0:ℝ) < n := by exact_mod_cast hn
      rw [inv_mul_le_iff₀ this]; simpa using h1
  have hAm : ∀ n, Measurable fun w => birkhoffAverage ℝ T F n w := fun n => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact (Finset.measurable_sum _ fun i _ => hFi i).const_mul _
  have hl : Tendsto (fun n => ∫ w, h w * birkhoffAverage ℝ T F n w ∂μ) atTop
      (𝓝 (∫ w, h w * U w ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hh.mul (hAm n)).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hh1] with w h1
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one' h1 (abs_nonneg _) (hA n w)
    · filter_upwards [hU] with w h1; exact h1.const_mul _
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h1 : ∀ w, h w * birkhoffAverage ℝ T F n w
      = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, h w * F (T^[i] w) := fun w => by
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [h1]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hint i]
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast hn.ne')]

/-- `1[w₀ = 2] F(σw)`. -/
def Gf (F : R → ℝ) (w : R) : ℝ := if w 0 then F (tl w) else 0

/-- The total length of the first `n` deletions. -/
noncomputable def tot (y : R) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, kk (nx^[i] y)

lemma nx_tot (y : R) (n : ℕ) : nx^[n] y = tl^[tot y n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', nx, tot, Finset.sum_range_succ, Nat.add_comm,
      Function.iterate_add_apply, ← tot, ← ih]

lemma sum_tot {y : R} (hy : ∀ i : ℕ, ∃ j, Beg j (nx^[i] y)) (F : R → ℝ) (n : ℕ) :
    birkhoffSum tl (Gf F) (tot y n) y = birkhoffSum nx (F ∘ nx) n y := by
  induction n with
  | zero => simp [tot, birkhoffSum]
  | succ n ih =>
    obtain ⟨j, hj⟩ := hy n
    rw [tot, Finset.sum_range_succ, ← tot, birkhoffSum, Finset.sum_range_add, ← birkhoffSum, ih,
      birkhoffSum, birkhoffSum, Finset.sum_range_succ]
    congr 1
    have h1 : ∀ i, tl^[tot y n + i] y = tl^[i] (nx^[n] y) := fun i => by
      rw [nx_tot, ← Function.iterate_add_apply, Nat.add_comm]
    simp only [h1]
    rw [kk_beg hj, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · rw [Gf, tl_iter_apply, Nat.zero_add, hj.2, ite_eq_left rfl, Function.comp_apply, nx_beg hj,
        Function.iterate_succ_apply']
    · intro i hi
      rw [Gf, tl_iter_apply, Nat.zero_add, hj.1 i (Finset.mem_range.1 hi)]; simp

lemma le_tot {y : R} (hy : ∀ i : ℕ, ∃ j, Beg j (nx^[i] y)) (n : ℕ) : n ≤ tot y n := by
  have : ∑ i ∈ Finset.range n, 1 ≤ tot y n := Finset.sum_le_sum fun i _ => by
    obtain ⟨j, hj⟩ := hy i; rw [kk_beg hj]; omega
  simpa using this

lemma avg_nx {y : R} (hy : ∀ i : ℕ, ∃ j, Beg j (nx^[i] y)) (F : R → ℝ) {g p : ℝ} (hp : 0 < p)
    (h1 : Tendsto (fun n => birkhoffAverage ℝ tl (Gf F) n y) atTop (𝓝 g))
    (h2 : Tendsto (fun n => birkhoffAverage ℝ tl (Gf fun _ => 1) n y) atTop (𝓝 p)) :
    Tendsto (fun n => birkhoffAverage ℝ nx (F ∘ nx) n y) atTop (𝓝 (g / p)) := by
  have ht : Tendsto (tot y) atTop atTop := tendsto_atTop_mono (le_tot hy) tendsto_id
  refine ((h1.comp ht).div (h2.comp ht) hp.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h3 : (0:ℝ) < tot y n := by exact_mod_cast hn.trans_le (le_tot hy n)
  have h4 : birkhoffSum nx ((fun _ => (1:ℝ)) ∘ nx) n y = n := by simp [birkhoffSum]
  simp only [Pi.div_apply, Function.comp_def, birkhoffAverage, smul_eq_mul]
  rw [sum_tot hy, sum_tot hy, h4, mul_div_mul_left _ _ (inv_pos.2 h3).ne', div_eq_inv_mul]; rfl

lemma measurable_Gf {F : R → ℝ} (hF : Measurable F) : Measurable (Gf F) :=
  Measurable.ite (measurableSet_one 0) (hF.comp measurable_tl) measurable_const

lemma ae_of_bind {μ : Measure R} {κ : Kernel R R} (hκ : μ.bind κ = μ) {P : R → Prop}
    (hP : MeasurableSet {y | P y}) (h : ∀ᵐ w ∂μ, ∀ᵐ y ∂(κ w), P y) : ∀ᵐ y ∂μ, P y := by
  rw [ae_iff]
  conv_lhs => rw [← hκ]
  change (μ.bind κ) {y | P y}ᶜ = 0
  rw [Measure.bind_apply hP.compl κ.aemeasurable]
  rw [lintegral_eq_zero_iff (κ.measurable_coe hP.compl)]
  filter_upwards [h] with w hw; exact ae_iff.1 hw

/-- An ergodic law charged by `2`s a.s. has `ν[2] > 0`. -/
lemma two_pos_of_fin {ν : Measure R} [IsProbabilityMeasure ν] (hν : MeasurePreserving tl ν ν)
    (hf : ∀ᵐ w ∂ν, ∃ j, Beg j w) : 0 < ν.real {w | w 0 = true} := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
  have h1 : ν {w | w 0 = true} = 0 := (measureReal_eq_zero_iff (by finiteness)).1 h0.symm
  have h2 : ∀ᵐ w ∂ν, ∀ j : ℕ, w j ≠ true := ae_all_iff.2 fun j => by
    have h3 : ∀ᵐ w ∂ν, w 0 ≠ true := by rw [ae_iff]; simpa using h1
    filter_upwards [(hν.iterate j).quasiMeasurePreserving.ae h3] with w hw
    rwa [tl_iter_apply, Nat.zero_add] at hw
  have h4 : ∀ᵐ w ∂ν, False := by
    filter_upwards [h2, hf] with w h3 ⟨j, hj⟩; exact h3 j hj.2
  exact IsProbabilityMeasure.ne_zero ν (by simpa using h4)

/-- The components of a doubly invariant law factor at the first letter. -/
theorem split_first {μ : Measure R} [IsProbabilityMeasure μ] (hσ : MeasurePreserving tl μ μ)
    (hn : MeasurePreserving nx μ μ) (hf : ∀ᵐ w ∂μ, ∃ j, Beg j w) {κ : Kernel R R}
    [IsMarkovKernel κ] (hκ : μ.bind κ = μ) (he : ∀ᵐ w ∂μ, Ergodic tl (κ w))
    {F : R → ℝ} (hF : Measurable F) (hF0 : ∀ w, 0 ≤ F w) (hF1 : ∀ w, F w ≤ 1) :
    ∀ᵐ w ∂μ, ∫ y, Gf F y ∂(κ w) = (κ w).real {y | y 0 = true} * ∫ y, F y ∂(κ w) := by
  let U : R → ℝ := fun y => limsup (fun n => birkhoffAverage ℝ tl F n y) atTop
  let V : R → ℝ := fun y => limsup (fun n => birkhoffAverage ℝ tl (Gf F) n y) atTop
  let W : R → ℝ := fun y => limsup (fun n => birkhoffAverage ℝ tl (Gf fun _ => 1) n y) atTop
  have hBm : ∀ {T : R → R} {F : R → ℝ}, Measurable T → Measurable F → ∀ n,
      Measurable fun w => birkhoffAverage ℝ T F n w := fun {T F} hT hF n => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
    exact (Finset.measurable_sum _ fun i _ => hF.comp (hT.iterate i)).const_mul _
  have hG := measurable_Gf hF
  have hG1 := measurable_Gf (measurable_const (a := (1:ℝ)))
  have hUm : Measurable U := Measurable.limsup (hBm measurable_tl hF)
  have hVm : Measurable V := Measurable.limsup (hBm measurable_tl hG)
  have hWm : Measurable W := Measurable.limsup (hBm measurable_tl hG1)
  let h : R → ℝ := fun y => U y - V y / W y
  have hhm : Measurable h := hUm.sub (hVm.div hWm)
  have hall : ∀ᵐ y ∂μ, ∀ i : ℕ, ∃ j, Beg j (nx^[i] y) :=
    ae_all_iff.2 fun i => (hn.iterate i).quasiMeasurePreserving.ae hf
  have hall' : ∀ᵐ w ∂μ, ∀ᵐ y ∂(κ w), ∀ i : ℕ, ∃ j, Beg j (nx^[i] y) :=
    Measure.ae_ae_of_ae_bind κ.aemeasurable (by rw [hκ]; exact hall)
  have hGb : ∀ y, 0 ≤ Gf F y ∧ Gf F y ≤ Gf (fun _ => 1) y ∧ Gf (fun _ => 1) y ≤ 1 := fun y => by
    unfold Gf; split_ifs <;> simp [hF0, hF1]
  -- on a component
  have comp : ∀ᵐ w ∂μ, 0 < (κ w).real {y | y 0 = true} ∧ ∀ᵐ y ∂(κ w),
      Tendsto (fun n => birkhoffAverage ℝ tl F n y) atTop (𝓝 (U y)) ∧
      Tendsto (fun n => birkhoffAverage ℝ nx (F ∘ nx) n y) atTop (𝓝 (V y / W y)) ∧
      U y = ∫ y, F y ∂(κ w) ∧
      V y / W y = (∫ y, Gf F y ∂(κ w)) / (κ w).real {y | y 0 = true} := by
    filter_upwards [he, hall'] with w hw hfw
    have iF : Integrable F (κ w) := integrable_of_bd hF (C := 1) fun y => by
      rw [abs_of_nonneg (hF0 y)]; exact hF1 y
    have iG : Integrable (Gf F) (κ w) := integrable_of_bd hG (C := 1) fun y => by
      rw [abs_of_nonneg (hGb y).1]; exact (hGb y).2.1.trans (hGb y).2.2
    have iG1 : Integrable (Gf fun _ => 1) (κ w) := integrable_of_bd hG1 (C := 1) fun y => by
      rw [abs_of_nonneg ((hGb y).1.trans (hGb y).2.1)]; exact (hGb y).2.2
    have hp := two_pos_of_fin hw.toMeasurePreserving (hfw.mono fun y hy => hy 0)
    have eG1 : ∫ y, Gf (fun _ => 1) y ∂(κ w) = (κ w).real {y | y 0 = true} := by
      rw [← integral_indicator_one (measurableSet_one 0)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [Gf, Set.indicator]
    refine ⟨hp, ?_⟩
    filter_upwards [hfw, hw.ae_tendsto_birkhoffAverage iF, hw.ae_tendsto_birkhoffAverage iG,
      hw.ae_tendsto_birkhoffAverage iG1] with y h0 h1 h2 h3
    have eU : U y = _ := h1.limsup_eq
    have eV : V y = _ := h2.limsup_eq
    have eW : W y = _ := h3.limsup_eq
    rw [eG1] at eW h3
    refine ⟨by rw [eU]; exact h1, ?_, eU, by rw [eV, eW]⟩
    rw [eV, eW]; exact avg_nx h0 F hp h2 h3
  -- on `μ`
  have c1 : ∀ᵐ y ∂μ, Tendsto (fun n => birkhoffAverage ℝ tl F n y) atTop (𝓝 (U y)) :=
    ae_of_bind hκ (measurableSet_tendsto_fun (hBm measurable_tl hF) hUm)
      (comp.mono fun w hw => hw.2.mono fun y hy => hy.1)
  have c2 : ∀ᵐ y ∂μ, Tendsto (fun n => birkhoffAverage ℝ nx (F ∘ nx) n y) atTop
      (𝓝 (V y / W y)) :=
    ae_of_bind hκ (measurableSet_tendsto_fun (hBm measurable_nx (hF.comp measurable_nx))
      (hVm.div hWm)) (comp.mono fun w hw => hw.2.mono fun y hy => hy.2.1)
  have c3 : ∀ᵐ y ∂μ, h (tl y) = h y := by
    refine ae_of_bind hκ (measurableSet_eq_fun (hhm.comp measurable_tl) hhm) ?_
    filter_upwards [comp, he] with w ⟨_, hw⟩ hew
    filter_upwards [hw, hew.quasiMeasurePreserving.ae hw] with y h1 h2
    simp only [h, h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2]
  have bd : ∀ᵐ w ∂μ, (0 ≤ ∫ y, F y ∂(κ w) ∧ ∫ y, F y ∂(κ w) ≤ 1) ∧
      0 ≤ (∫ y, Gf F y ∂(κ w)) / (κ w).real {y | y 0 = true} ∧
      (∫ y, Gf F y ∂(κ w)) / (κ w).real {y | y 0 = true} ≤ 1 := by
    filter_upwards [comp] with w ⟨hp, _⟩
    have iF : Integrable F (κ w) := integrable_of_bd hF (C := 1) fun y => by
      rw [abs_of_nonneg (hF0 y)]; exact hF1 y
    have iG : Integrable (Gf F) (κ w) := integrable_of_bd hG (C := 1) fun y => by
      rw [abs_of_nonneg (hGb y).1]; exact (hGb y).2.1.trans (hGb y).2.2
    refine ⟨⟨integral_nonneg hF0, ?_⟩, div_nonneg (integral_nonneg fun y => (hGb y).1) hp.le, ?_⟩
    · simpa using integral_mono iF (integrable_const 1) hF1
    · rw [div_le_one hp, ← integral_indicator_one (measurableSet_one 0)]
      refine integral_mono iG ((integrable_const 1).indicator (measurableSet_one 0)) fun y => ?_
      refine (hGb y).2.1.trans (le_of_eq ?_); simp [Gf, Set.indicator]
  have c4 : ∀ᵐ y ∂μ, |h y| ≤ 1 := by
    refine ae_of_bind hκ (measurableSet_le hhm.abs measurable_const) ?_
    filter_upwards [comp, bd] with w ⟨_, hw⟩ hb
    filter_upwards [hw] with y h1
    simp only [h, h1.2.2.1, h1.2.2.2]; rw [abs_le]; constructor <;> linarith [hb.1.1, hb.1.2, hb.2.1, hb.2.2]
  have c5 : ∀ᵐ y ∂μ, |U y| ≤ 1 ∧ |V y / W y| ≤ 1 := by
    refine ae_of_bind hκ ((measurableSet_le hUm.abs measurable_const).inter
      (measurableSet_le (hVm.div hWm).abs measurable_const)) ?_
    filter_upwards [comp, bd] with w ⟨_, hw⟩ hb
    filter_upwards [hw] with y h1
    rw [h1.2.2.1, h1.2.2.2, abs_of_nonneg hb.1.1, abs_of_nonneg hb.2.1]; exact ⟨hb.1.2, hb.2.2⟩
  have c6 : ∀ᵐ y ∂μ, h (nx y) = h y := by
    have : ∀ᵐ y ∂μ, ∀ m : ℕ, h (tl^[m] y) = h y := ae_all_iff.2 fun m => by
      induction m with
      | zero => exact ae_of_all _ fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, (hσ.iterate i).quasiMeasurePreserving.ae c3] with w h1 h2
        rw [Function.iterate_succ_apply', h2, h1]
    filter_upwards [this] with y hy; exact hy _
  have hFa : ∀ w, |F w| ≤ 1 := fun w => by rw [abs_of_nonneg (hF0 w)]; exact hF1 w
  have i1 := integral_inv_avg hσ hhm hF hFa c4 c3 c1
  have i2 := integral_inv_avg hn hhm (hF.comp measurable_nx) (fun w => hFa _) c4 c6 c2
  have i3 : ∫ w, h w * (F ∘ nx) w ∂μ = ∫ w, h w * F w ∂μ := by
    calc _ = ∫ w, (fun x => h x * F x) (nx w) ∂μ :=
          integral_congr_ae (by filter_upwards [c6] with w h1; simp only [h1, Function.comp_apply])
      _ = ∫ x, h x * F x ∂(μ.map nx) :=
          (integral_map hn.measurable.aemeasurable (hhm.mul hF).aestronglyMeasurable).symm
      _ = _ := by rw [hn.map_eq]
  have j1 : Integrable (fun w => h w * U w) μ :=
    Integrable.of_bound (hhm.mul hUm).aestronglyMeasurable 1 (by
      filter_upwards [c4, c5] with w h1 h2
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one' h1 (abs_nonneg _) h2.1)
  have j2 : Integrable (fun w => h w * (V w / W w)) μ :=
    Integrable.of_bound (hhm.mul (hVm.div hWm)).aestronglyMeasurable 1 (by
      filter_upwards [c4, c5] with w h1 h2
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one' h1 (abs_nonneg _) h2.2)
  have i4 : ∫ w, h w * h w ∂μ = 0 := by
    have : ∀ w, h w * h w = h w * U w - h w * (V w / W w) := fun w => by simp only [h]; ring
    simp only [this]; rw [integral_sub j1 j2]; linarith
  have i5 : ∀ᵐ w ∂μ, h w = 0 := by
    have hhi : Integrable (fun w => h w * h w) μ :=
      Integrable.of_bound (hhm.mul hhm).aestronglyMeasurable 1 (by
        filter_upwards [c4] with w h1
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one' h1 (abs_nonneg _) h1)
    have := (integral_eq_zero_iff_of_nonneg (fun w => mul_self_nonneg (h w)) hhi).1 i4
    filter_upwards [this] with w hw; exact mul_self_eq_zero.1 hw
  have i6 : ∀ᵐ w ∂μ, ∀ᵐ y ∂(κ w), h y = 0 :=
    Measure.ae_ae_of_ae_bind κ.aemeasurable (by rw [hκ]; exact i5)
  filter_upwards [comp, i6] with w ⟨hp, hw⟩ h0
  obtain ⟨y, h1, h2⟩ := (hw.and h0).exists
  simp only [h, h1.2.2.1, h1.2.2.2] at h2
  have : ∫ y, F y ∂(κ w) = (∫ y, Gf F y ∂(κ w)) / (κ w).real {y | y 0 = true} := by linarith
  rw [this, mul_div_cancel₀ _ hp.ne']

/-- **Theorem 19(b), first part.** A probability on rays invariant under `σ` and under
`w ↦ σ^{k(w)} w` is a mixture of i.i.d. laws. -/
theorem theorem19b_mix {μ : Measure R} [IsProbabilityMeasure μ] (hσ : MeasurePreserving tl μ μ)
    (hn : MeasurePreserving nx μ μ) (hf : ∀ᵐ w ∂μ, ∃ j, Beg j w) :
    ∃ κ : Kernel R R, IsMarkovKernel κ ∧ μ.bind κ = μ ∧
      ∀ᵐ w ∂μ, ∃ p, 0 < p ∧ p ≤ 1 ∧ Iid (κ w) p := by
  obtain ⟨κ, hκm, hκ, he⟩ := hσ.exists_ergodic_decomposition
  refine ⟨κ, hκm, hκ, ?_⟩
  have hf' : ∀ᵐ w ∂μ, ∀ᵐ y ∂(κ w), ∃ j, Beg j y :=
    Measure.ae_ae_of_ae_bind κ.aemeasurable (by rw [hκ]; exact hf)
  have key : ∀ᵐ w ∂μ, ∀ v : List Bool,
      ws (κ w) (true :: v) = (κ w).real {y | y 0 = true} * ws (κ w) v := by
    refine ae_all_iff.2 fun v => ?_
    have hm := measurableSet_ws v
    let F : R → ℝ := {w | pre v.length w = v}.indicator 1
    have hF01 : ∀ w, 0 ≤ F w ∧ F w ≤ 1 := fun w => by
      simp only [F, Set.indicator]; split_ifs <;> simp
    filter_upwards [split_first hσ hn hf hκ he (measurable_one.indicator hm)
      (fun w => (hF01 w).1) fun w => (hF01 w).2] with w hw
    rw [integral_indicator_one hm] at hw
    change _ = _ * ws (κ w) v at hw
    rw [← hw, ws, ← integral_indicator_one (measurableSet_ws _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Gf, Set.indicator, Set.mem_ofPred_eq, List.length_cons, pre_cons, List.cons.injEq]
    cases y 0 <;> simp
  filter_upwards [key, he, hf'] with w h1 h2 h3
  refine ⟨_, two_pos_of_fin h2.toMeasurePreserving h3, measureReal_le_one, fun v => ?_⟩
  induction v with
  | nil => rw [ws_nil]; simp [iw]
  | cons x v ih =>
    have h4 := ws_cons h2.toMeasurePreserving.map_eq v
    rw [h1, ih] at h4
    cases x
    · simp only [iw, List.map_cons, List.prod_cons] at h4 ⊢
      simp only [Bool.false_eq_true, ite_false]; linarith
    · rw [h1, ih]; simp [iw]

/-- Predictors that become independent of the past force an i.i.d. law. -/
lemma iid_of_pred {β : Measure R} [IsProbabilityMeasure β] (hσ : β.map tl = β) {c e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ u : List Bool, u.length = n →
      |ws β (u ++ [true]) - c n * ws β u| ≤ e n * ws β u) : Iid β (ws β [true]) := by
  have step : ∀ v, ∀ᶠ n in atTop, |ws β (v ++ [true]) - c n * ws β v| ≤ e n * ws β v := fun v => by
    filter_upwards [h, eventually_ge_atTop v.length] with n hn hv
    have h1 : ∀ u : List Bool, u.length = n - v.length →
        |ws β (u ++ (v ++ [true])) - c n * ws β (u ++ v)| ≤ e n * ws β (u ++ v) := fun u hu => by
      have := hn (u ++ v) (by simp [hu]; omega)
      rwa [List.append_assoc] at this
    have a1 := SW_cons hσ (n - v.length) (v ++ [true])
    have a2 := SW_cons hσ (n - v.length) v
    have b1 : SW (n - v.length) (fun u => ws β (u ++ (v ++ [true])))
        ≤ SW (n - v.length) (fun u => (c n + e n) * ws β (u ++ v)) :=
      SW_mono fun u hu => by have := (abs_le.1 (h1 u hu)).2; linarith
    have b2 : SW (n - v.length) (fun u => (c n - e n) * ws β (u ++ v))
        ≤ SW (n - v.length) (fun u => ws β (u ++ (v ++ [true]))) :=
      SW_mono fun u hu => by have := (abs_le.1 (h1 u hu)).1; linarith
    rw [SW_mul, a1, a2] at b1 b2
    rw [abs_le]; constructor <;> linarith
  have key : ∀ v, ws β (v ++ [true]) = ws β [true] * ws β v := fun v => by
    have h2 : ∀ᶠ n in atTop, |ws β (v ++ [true]) - ws β [true] * ws β v| ≤ 2 * ws β v * e n := by
      filter_upwards [step v, step []] with n h3 h4
      rw [List.nil_append, ws_nil, mul_one, mul_one] at h4
      have h5 := mul_le_mul_of_nonneg_right h4 (ws_nonneg β v)
      rw [← abs_of_nonneg (ws_nonneg β v), ← abs_mul, abs_of_nonneg (ws_nonneg β v)] at h5
      rw [abs_le] at h3 h5 ⊢
      constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]
    have h6 : |ws β (v ++ [true]) - ws β [true] * ws β v| ≤ 0 := by
      refine ge_of_tendsto ?_ h2
      simpa using he.const_mul (2 * ws β v)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h6)
  intro v
  induction v using List.reverseRecOn with
  | nil => rw [ws_nil]; simp [iw]
  | append_singleton v b ih =>
    rw [iw_app, iw_single, ← ih]
    cases b
    · have := ws_add β v
      rw [key] at this; simp only [Bool.false_eq_true, ite_false]; linarith
    · rw [key]; simp only [ite_true]; ring

/-- A mixture of i.i.d. laws is exchangeable. -/
lemma ws_exch {μ : Measure R} [IsProbabilityMeasure μ] {κ : Kernel R R} (hκ : μ.bind κ = μ)
    (h : ∀ᵐ w ∂μ, ∃ p, 0 < p ∧ p ≤ 1 ∧ Iid (κ w) p) [IsMarkovKernel κ] {u v : List Bool}
    (huv : ∀ p, iw p u = iw p v) : ws μ u = ws μ v := by
  have e : ∀ v, μ {w | pre v.length w = v} = ∫⁻ w, κ w {w | pre v.length w = v} ∂μ := fun v => by
    conv_lhs => rw [← hκ]
    exact Measure.bind_apply (measurableSet_ws v) κ.aemeasurable
  rw [ws, ws, measureReal_def, measureReal_def, e, e]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h] with w ⟨p, _, _, hp⟩
  have h1 : ws (κ w) u = ws (κ w) v := by rw [hp, hp, huv]
  rw [ws, ws] at h1
  rw [← ofReal_measureReal, ← ofReal_measureReal, h1]

/-- **Theorem 19(b), second part.** A law as in (a) which is also shift invariant is i.i.d. -/
theorem theorem19b_iid {β : Measure R} (hβ : Adm β) {n₀ : ℕ} {ε : ℝ} {δ : ℕ → ℝ} (hε : 0 < ε)
    (hF : Far β n₀ ε δ) (hs : Summable δ) (hl : ∀ τ > 0, ∃ᶠ d in atTop, 2 ^ d * δ d < τ)
    (hσ : β.map tl = β) : ∃ p, 0 < p ∧ p < 1 ∧ Iid β p := by
  have := hβ.prob
  obtain ⟨q, hq, hδ, hq1, hqc⟩ := hF.exists_reg hε
  -- all words have positive mass
  have hpos : ∀ v, 0 < ws β v := fun v => by
    obtain ⟨u, hu, h0⟩ := exists_pos β n₀
    have h1 := hF.pos_app hε hu.ge h0 v
    refine h1.trans_le ?_
    rw [← SW_cons hσ u.length v]
    exact le_SW (F := fun u => ws β (u ++ v)) u fun u _ => ws_nonneg β _
  -- the regularity holds without a prefix
  have hreg : ∀ v, |ws β (v ++ [true]) - q v * ws β v| ≤ δ v.length / 2 * ws β v := fun v => by
    have h1 := fun u (hu : u.length = n₀) => abs_le.1 (hq.reg u v hu.ge)
    have a1 := SW_cons hσ n₀ (v ++ [true])
    have a2 := SW_cons hσ n₀ v
    have b1 : SW n₀ (fun u => ws β (u ++ (v ++ [true])))
        ≤ SW n₀ (fun u => (q v + δ v.length / 2) * ws β (u ++ v)) :=
      SW_mono fun u hu => by have := (h1 u hu).2; rw [List.append_assoc] at this; linarith
    have b2 : SW n₀ (fun u => (q v - δ v.length / 2) * ws β (u ++ v))
        ≤ SW n₀ (fun u => ws β (u ++ (v ++ [true]))) :=
      SW_mono fun u hu => by have := (h1 u hu).1; rw [List.append_assoc] at this; linarith
    rw [SW_mul, a1, a2] at b1 b2
    rw [abs_le]; constructor <;> linarith
  have hδ0 := hs.tendsto_atTop_zero
  suffices H : Iid β (ws β [true]) by
    refine ⟨_, hpos _, ?_, H⟩
    have h1 := hpos [false]
    rw [H, iw_single] at h1; simpa using h1
  by_cases hη : ∃ v, eta β v ≠ 0
  · obtain ⟨v, hv⟩ := hη
    have hf := fair_of_eta hβ hε hq hδ hs hqc hl hv
    refine iid_of_pred hσ (c := fun _ => 1 / 2) (e := δ) hδ0 (Eventually.of_forall fun n u hu => ?_)
    have h1 := abs_le.1 (hreg u)
    have h2 := abs_le.1 (hf u)
    rw [hu] at h1 h2
    have h3 := hpos u
    rw [abs_le]; constructor <;> nlinarith
  push Not at hη
  have hp : IsProbabilityMeasure (β.map nx) :=
    (Measure.isProbabilityMeasure_map_iff measurable_nx.aemeasurable).2 inferInstance
  have hn : β.map nx = β := (ext_ws fun v => sub_eq_zero.1 (hη v)).symm
  obtain ⟨κ, hκm, hκ, hi⟩ := theorem19b_mix ⟨measurable_tl, hσ⟩ ⟨measurable_nx, hn⟩ hβ.fin
  have hD : ∀ n (u u' : List Bool), u.length = n → u'.length = n →
      |q (u ++ u') - q (u' ++ u)| ≤ δ (n + n) := fun n u u' hu hu' => by
    have h1 := abs_le.1 (hreg (u ++ u'))
    have h2 := abs_le.1 (hreg (u' ++ u))
    have h3 : ws β (u ++ u' ++ [true]) = ws β (u' ++ u ++ [true]) :=
      ws_exch hκ hi fun p => by simp only [iw_app]; ring
    have h6 : ws β (u ++ u') = ws β (u' ++ u) := ws_exch hκ hi fun p => by simp only [iw_app]; ring
    rw [h3, h6] at h1
    rw [List.length_append, hu, hu'] at h1 h2
    have h4 := hpos (u' ++ u)
    have h5 : |q (u ++ u') - q (u' ++ u)| * ws β (u' ++ u) ≤ δ (n + n) * ws β (u' ++ u) := by
      rw [← abs_of_pos h4, ← abs_mul, abs_of_pos h4, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact le_of_mul_le_mul_right h5 h4
  have hlim : Tendsto (fun n => 3 / 2 * δ n + δ (n + n)) atTop (𝓝 0) := by
    have := (hδ0.const_mul (3 / 2)).add
      (hδ0.comp (tendsto_atTop_mono (fun n : ℕ => Nat.le_add_right n n) tendsto_id))
    simpa using this
  refine iid_of_pred hσ (c := fun n => q (List.replicate n true)) hlim
    (Eventually.of_forall fun n u hu => ?_)
  have hr : (List.replicate n true).length = n := by simp
  have h1 := abs_le.1 (hreg u)
  have h2 := abs_le.1 (hD n u _ hu hr)
  have h3 := abs_le.1 (hqc (List.replicate n true) u)
  have h4 := abs_le.1 (hqc u (List.replicate n true))
  rw [hu] at h1 h3
  rw [hr] at h4
  have h5 := hpos u
  have h6 : |q u - q (List.replicate n true)| ≤ δ n + δ (n + n) := by
    rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have h7 := abs_le.1 h6
  have h8 := mul_le_mul_of_nonneg_right h7.1 h5.le
  have h9 := mul_le_mul_of_nonneg_right h7.2 h5.le
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2]

end Ray
end DZ
end Kol
