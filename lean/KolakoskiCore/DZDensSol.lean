import KolakoskiCore.DZDensity
import KolakoskiCore.DZBalance

/-!
# dekking-zero-one §10.9: Theorem 17 (c), (d)

`theorem17c`: the nonnegative integrable solutions of `𝒜f = f` are the multiples of `dν/d𝔪`.
`theorem17d`: `ν ≪ 𝔪` if and only if `Σ (ω_n/L_n)² < ∞` with positive probability, if and only if
almost surely; `theorem17d_suff`: the second-moment condition.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Theorem 17(c) -/

lemma ae_can : ∀ᵐ x ∂fms, can x = x := by
  exact (ae_map_iff measurable_can.aemeasurable
    (measurableSet_eq_fun measurable_can measurable_id)).2 (ae_of_all _ fun v => can_can v)

/-- The law on states with density `f`. -/
noncomputable def dl (f : R → ℝ) : Measure R := fms.withDensity fun x => ENNReal.ofReal (f x)

lemma dl_ac (f : R → ℝ) : dl f ≪ fms := withDensity_absolutelyContinuous _ _

lemma ae_can_set (S : Set R) : (can ⁻¹' S : Set R) =ᵐ[fms] S := by
  filter_upwards [ae_can] with x hx
  rw [mem_preimage, hx]

lemma dl_can (f : R → ℝ) : (dl f).map can = dl f := by
  ext S hS
  rw [Measure.map_apply measurable_can hS]
  exact measure_congr ((dl_ac f).ae_le (ae_can_set S))

lemma dl_Ac {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (hf : Measurable f) (hfs : IsSt f) :
    dl (Ac (3 / 2) f) = Sst pL (dl f) := by
  ext S hS
  have hcS := measurable_can hS
  have hfm : Measurable fun x => ENNReal.ofReal (f x) := hf.ennreal_ofReal
  have hg : Measurable ((can ⁻¹' S).indicator (1 : R → ℝ≥0∞)) := measurable_one.indicator hcS
  have hgs : IsSt ((can ⁻¹' S).indicator (1 : R → ℝ≥0∞)) := fun v => by
    by_cases hv : can v ∈ S <;> simp [indicator, mem_preimage, can_rho, hv]
  have h := duality (t := 3 / 2) (by norm_num) h0 hf hfs hg hgs
  have h1 : dl (Ac (3 / 2) f) S =
      ∫⁻ x, (can ⁻¹' S).indicator (1 : R → ℝ≥0∞) x * ENNReal.ofReal (Ac (3 / 2) f x) ∂fms := by
    rw [← measure_congr ((dl_ac _).ae_le (ae_can_set S)), dl, withDensity_apply _ hcS,
      ← lintegral_indicator hcS]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ can ⁻¹' S <;> simp [hx]
  have hLm : Measurable (Lc (3 / 2) ((can ⁻¹' S).indicator (1 : R → ℝ≥0∞))) := by
    rw [show Lc (3 / 2) ((can ⁻¹' S).indicator (1 : R → ℝ≥0∞)) = fun y => ⨆ n,
      ∑ j ∈ Finset.range n, wq 1 (1 / (2 * (3 / 2))) j *
        ((can ⁻¹' S).indicator (1 : R → ℝ≥0∞) (chi (j, false) y) +
          (can ⁻¹' S).indicator (1 : R → ℝ≥0∞) (chi (j, true) y)) from
      funext fun y => ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun n => Finset.measurable_sum _ fun j _ =>
      ((hg.comp (measurable_chi _)).add (hg.comp (measurable_chi _))).const_mul _
  rw [h1, h, Sst_apply _ _ hS]
  refine (lintegral_withDensity_eq_lintegral_mul fms hfm hLm).symm.trans ?_
  change ∫⁻ y, Lc (3 / 2) _ y ∂(dl f) = _
  simp only [Lc]
  rw [lintegral_tsum (f := fun j y => wq 1 (1 / (2 * (3 / 2))) j *
      ((can ⁻¹' S).indicator (1 : R → ℝ≥0∞) (chi (j, false) y) +
        (can ⁻¹' S).indicator (1 : R → ℝ≥0∞) (chi (j, true) y))) fun j =>
    (((hg.comp (measurable_chi _)).add (hg.comp (measurable_chi _))).const_mul _).aemeasurable]
  refine tsum_congr fun j => ?_
  have e : ∀ i, ∫⁻ y, (can ⁻¹' S).indicator (1 : R → ℝ≥0∞) (chi (j, i) y) ∂(dl f) =
      dl f (chi (j, i) ⁻¹' S) := fun i => by
    rw [← lintegral_indicator_one (measurable_chi _ hS)]
    refine lintegral_congr fun y => ?_
    have e2 : chi (j, i) y ∈ can ⁻¹' S ↔ y ∈ chi (j, i) ⁻¹' S := by
      rw [mem_preimage, mem_preimage, can_chi]
    by_cases hy : y ∈ chi (j, i) ⁻¹' S
    · rw [indicator_of_mem hy, indicator_of_mem (e2.2 hy)]; rfl
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h' => hy (e2.1 h')]
  refine (lintegral_const_mul _
    ((hg.comp (measurable_chi (j, false))).add (hg.comp (measurable_chi (j, true))))).trans ?_
  have e3 := lintegral_add_left (μ := dl f) (hg.comp (measurable_chi (j, false)))
    ((can ⁻¹' S).indicator (1 : R → ℝ≥0∞) ∘ chi (j, true))
  simp only [Function.comp_apply] at e3
  simp only [Pi.add_apply, Function.comp_apply]
  rw [e3, e, e, pL]
  norm_num

lemma Sst_smul (p : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (μ : Measure R) : Sst p (c • μ) = c • Sst p μ := by
  ext S hS
  rw [smul_apply, Sst_apply _ _ hS, Sst_apply _ _ hS, smul_eq_mul, ← ENNReal.tsum_mul_left]
  simp only [smul_apply, smul_eq_mul]
  refine tsum_congr fun j => ?_
  ring

lemma nms_can : nms.map can = nms := map_can_can nm
lemma nms_stat : Sst pL nms = nms := (theorem16b.1 nms inferInstance nms_can).2 rfl

lemma dl_eq_iff {f g : R → ℝ} (hf : Measurable f) (hg : Measurable g) (h0 : ∀ v, 0 ≤ f v)
    (h1 : ∀ v, 0 ≤ g v) : dl f = dl g ↔ f =ᵐ[fms] g := by
  rw [dl, dl, withDensity_eq_iff_of_sigmaFinite hf.ennreal_ofReal.aemeasurable
    hg.ennreal_ofReal.aemeasurable]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (h0 x) (h1 x)).1 hx
  · filter_upwards [h] with x hx using by rw [hx]

/-- The density `h = dν/d𝔪` (zero almost everywhere when `ν ⟂ 𝔪`). -/
noncomputable def hd' (x : R) : ℝ := (nms.rnDeriv fms x).toReal

lemma measurable_hd' : Measurable hd' := (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma dl_hd' {c : ℝ} (hc : 0 ≤ c) : dl (fun x => c * hd' x) =
    ENNReal.ofReal c • fms.withDensity (nms.rnDeriv fms) := by
  rw [dl, ← withDensity_smul _ (Measure.measurable_rnDeriv _ _)]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top nms fms] with x hx
  rw [ENNReal.ofReal_mul hc, hd', ENNReal.ofReal_toReal hx.ne]; rfl

/-- **Theorem 17(c).** The nonnegative integrable solutions of `𝒜f = f` (almost everywhere) are
exactly the nonnegative multiples of `h`. -/
theorem theorem17c {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (hf : Measurable f) (hfs : IsSt f)
    (hi : Integrable f fms) :
    Ac (3 / 2) f =ᵐ[fms] f ↔ ∃ c : ℝ, 0 ≤ c ∧ f =ᵐ[fms] fun x => c * hd' x := by
  have hA0 : ∀ v, 0 ≤ Ac (3 / 2) f v := fun v =>
    add_nonneg (Tm_nonneg (by norm_num) h0 _) (Tm_nonneg (by norm_num) h0 _)
  rw [← dl_eq_iff (measurable_Ac hf) hf hA0 h0, dl_Ac h0 hf hfs]
  have hh0 : ∀ x, 0 ≤ hd' x := fun x => ENNReal.toReal_nonneg
  have hfin : IsFiniteMeasure (dl f) := isFiniteMeasure_withDensity_ofReal hi.2
  constructor
  · intro h
    have key : dl f = dl f univ • nms := by
      by_cases hz : dl f univ = 0
      · rw [hz, zero_smul, Measure.measure_univ_eq_zero.1 hz]
      · have hpr : IsProbabilityMeasure ((dl f univ)⁻¹ • dl f) := ⟨by
          rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hz (measure_ne_top _ _)]⟩
        have h2 := (theorem16b.1 ((dl f univ)⁻¹ • dl f) hpr (by
          rw [Measure.map_smul _ measurable_can.aemeasurable, dl_can])).1 (by rw [Sst_smul, h])
        rw [← h2, smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_smul]
    have h3 : (dl f).rnDeriv fms =ᵐ[fms] fun x => ENNReal.ofReal (f x) :=
      Measure.rnDeriv_withDensity fms hf.ennreal_ofReal
    have h4 := Measure.rnDeriv_smul_left_of_ne_top nms fms (measure_ne_top (dl f) univ)
    rw [← key] at h4
    refine ⟨(dl f univ).toReal, ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [h3, h4] with x h5 h6
    rw [h5] at h6
    have := congrArg ENNReal.toReal h6
    rwa [ENNReal.toReal_ofReal (h0 x), Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul] at this
  · rintro ⟨c, hc, h⟩
    rw [(dl_eq_iff hf (measurable_hd'.const_mul c) h0 fun x => mul_nonneg hc (hh0 x)).2 h, dl_hd' hc]
    rcases theorem17b.1 with h1 | h1
    · rw [Measure.withDensity_rnDeriv_eq _ _ h1, Sst_smul, nms_stat]
    · rw [(Measure.withDensity_rnDeriv_eq_zero _ _).2 h1, smul_zero]
      have := Sst_smul pL 0 (0 : Measure R)
      rwa [zero_smul, zero_smul] at this

/-- If `ν ⟂ 𝔪`, the only solution is `0`. -/
theorem hd'_zero (h : nms ⟂ₘ fms) : hd' =ᵐ[fms] 0 := by
  filter_upwards [(Measure.rnDeriv_eq_zero nms fms).2 h] with x hx
  rw [hd', hx]; rfl

/-- **Theorem 17(c), bounded solutions.** -/
theorem theorem17c_bdd {f : R → ℝ} (h0 : ∀ v, 0 ≤ f v) (hf : Measurable f) (hfs : IsSt f) {C : ℝ}
    (hC : ∀ v, f v ≤ C) (h : ∀ v, Ac (3 / 2) f v = f v) :
    ∃ c : ℝ, 0 ≤ c ∧ f =ᵐ[fms] fun x => c * hd' x :=
  (theorem17c h0 hf hfs (Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (h0 v)]; exact hC v))).1 (ae_of_all _ h)

/-- **Theorem 17(c), last part.** A solution as in Theorem 13(ii) forces `ν ~ 𝔪`, with `h` and `1/h`
bounded. -/
theorem theorem17c_sol (h : SolA) : nms ≪ fms ∧ fms ≪ nms ∧
    ∃ a b : ℝ, 0 < a ∧ ∀ᵐ x ∂fms, a ≤ hd' x ∧ hd' x ≤ b := by
  obtain ⟨C, hC⟩ := BR_of_SolA h
  have h1 : ⨆ n, ENNReal.ofReal ((lp n : ℝ) / lm n) ≤ ENNReal.ofReal C := iSup_le fun n => by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (by exact_mod_cast one_le_lm n)]; exact hC n
  have hac : nms ≪ fms := by
    by_contra h2
    rw [theorem17a.2 h2] at h1
    exact absurd h1 (by simp)
  refine ⟨hac, theorem17b.2 hac, ?_⟩
  rw [theorem17a.1 hac] at h1
  have b1 : 1 ≤ essSup (nms.rnDeriv fms) fms := by
    rw [essSup_eq hac]
    refine le_trans ?_ (le_iSup _ 0); rw [bx_zero]; simp
  have a1 : essInf (nms.rnDeriv fms) fms ≤ 1 := by
    rw [essInf_eq hac]
    refine (iInf_le _ 0).trans ?_; rw [ax_zero]; simp
  have ha : essInf (nms.rnDeriv fms) fms ≠ 0 := fun h2 => by
    rw [h2, ENNReal.div_zero (fun h3 => by rw [h3] at b1; simp at b1)] at h1
    exact absurd h1 (by simp)
  have hat : essInf (nms.rnDeriv fms) fms ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top a1
  have hb : essSup (nms.rnDeriv fms) fms ≠ ⊤ := fun h2 => by
    rw [h2, ENNReal.top_div_of_ne_top hat] at h1
    exact absurd h1 (by simp)
  refine ⟨_, (essSup (nms.rnDeriv fms) fms).toReal, ENNReal.toReal_pos ha hat, ?_⟩
  filter_upwards [ENNReal.ae_le_essSup (μ := fms) (nms.rnDeriv fms),
    ae_essInf_le (μ := fms) (f := nms.rnDeriv fms)] with x h2 h3
  exact ⟨ENNReal.toReal_mono (ne_top_of_le_ne_top hb h2) h3, ENNReal.toReal_mono hb h2⟩

/-! ### Theorem 17(d) -/

lemma LL_succ_real (n : ℕ) (v : R) : (LL (n + 1) v : ℝ) = (3 * LL n v + d (Wt v n)) / 2 := by
  rw [LL, LL, Wt, lenE_real]

/-- The relative step of the ratios. -/
noncomputable def rst (n : ℕ) (v : R) : ℝ := lr (n + 1) v / lr n v - 1

lemma lr_succ (n : ℕ) (v : R) : lr (n + 1) v = lr n v * (1 + rst n v) := by
  have := (lr_pos n v).ne'
  rw [rst]; field_simp; ring

/-- `l_{n+1}/l_n = 1 + ω/(3L)`. -/
lemma rst_eq (n : ℕ) (v : R) : rst n v = 1 / 3 * (d (Wt v (n + 1)) / LL (n + 1) v) := by
  have h := LL_pos (n + 1) v
  rw [rst, lr, lr, LL_succ_real (n + 1), pow_succ]; field_simp; ring

lemma abs_rst (n : ℕ) (v : R) : |rst n v| ≤ 1 / 3 := by
  rw [rst_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3), abs_div, abs_of_pos (LL_pos (n + 1) v)]
  have := (div_le_one (LL_pos (n + 1) v)).2 (abs_dR (Wt v (n + 1)))
  linarith

lemma rst_dep (n : ℕ) : DepN (n + 1) (rst n) := fun v w h => by
  rw [rst, rst, lr_dep (n + 1) v w h, lr_dep n v w (h.mono n.le_succ)]

lemma rst_flp (n : ℕ) (v : R) : rst n (flp n v) = - rst n v := by
  have h1 := lr_flp n v
  rw [lr_succ, lr_succ, lr_dep n _ _ (flp_agr n v)] at h1
  have h2 := lr_pos n v
  have : lr n v * (rst n v + rst n (flp n v)) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left h2.ne'
  linarith

lemma rst_sq_dep (n : ℕ) : DepN n fun v => rst n v ^ 2 := fun v w h => by
  by_cases e : v n = w n
  · simp only [rst_dep n v w (fun k hk => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
      exacts [h k h', e])]
  · have : rst n v = rst n (flp n w) := rst_dep n _ _ fun k hk => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
      · rw [h k h', flp_agr n w k h']
      · rw [flp_self]; revert e; cases v k <;> cases w k <;> simp
    simp only [this, rst_flp, neg_sq]

/-- `Π_{j<n} (1 - c s_j²)`. -/
noncomputable def Pq (c : ℝ) (n : ℕ) (v : R) : ℝ := ∏ j ∈ Finset.range n, (1 - c * rst j v ^ 2)

lemma sq_rst_le (n : ℕ) (v : R) : rst n v ^ 2 ≤ 1 / 9 := by
  have := abs_rst n v
  rw [← sq_abs]; nlinarith [abs_nonneg (rst n v)]

lemma Pq_dep (c : ℝ) (n : ℕ) : DepN n (Pq c n) := fun v w h => by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [show rst j v ^ 2 = rst j w ^ 2 from
    rst_sq_dep j v w (h.mono (Finset.mem_range.1 hj).le)]

lemma Pq_pos {c : ℝ} (_ : 0 ≤ c) (h1 : c ≤ 1) (n : ℕ) (v : R) : 0 < Pq c n v :=
  Finset.prod_pos fun j _ => by nlinarith [sq_rst_le j v, sq_nonneg (rst j v)]

lemma Pq_succ (c : ℝ) (n : ℕ) (v : R) : Pq c (n + 1) v = Pq c n v * (1 - c * rst n v ^ 2) :=
  Finset.prod_range_succ _ _

lemma sqrt_step {s : ℝ} (hs : |s| ≤ 1 / 3) :
    √(1 + s) + √(1 - s) ≤ 2 * (1 - 1 / 8 * s ^ 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have h3 := Real.sq_sqrt (show 0 ≤ 1 + s by linarith)
  have h4 := Real.sq_sqrt (show 0 ≤ 1 - s by linarith)
  have h5 := Real.sqrt_nonneg (1 + s)
  have h6 := Real.sqrt_nonneg (1 - s)
  have h7 : √(1 + s) * √(1 - s) ≤ 1 - s ^ 2 / 2 := by
    rw [← Real.sqrt_mul (by linarith)]
    refine Real.sqrt_le_iff.2 ⟨by nlinarith, by nlinarith [sq_nonneg (s ^ 2)]⟩
  refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
  nlinarith [sq_nonneg (s ^ 2)]

/-- Almost surely, a positive limit of the ratios forces `Σ s_n² < ∞`. -/
lemma summable_of_pos : ∀ᵐ v ∂fm, (∃ c, 0 < c ∧ Tendsto (fun n => lr n v) atTop (𝓝 c)) →
    Summable fun n => rst n v ^ 2 := by
  have hP := fun n v => Pq_pos (c := 1 / 8) (by norm_num) (by norm_num) n v
  have hc := superm_conv (X := fun n v => √(lr n v) / Pq (1 / 8) n v)
    (fun n v w h => by simp only [lr_dep n v w h, Pq_dep _ n v w h])
    (fun n v => div_nonneg (Real.sqrt_nonneg _) (hP n v).le) fun n v => by
      have hf : Pq (1 / 8) (n + 1) (flp n v) = Pq (1 / 8) (n + 1) v := by
        rw [Pq_succ, Pq_succ, rst_flp, neg_sq, Pq_dep _ n _ _ (flp_agr n v)]
      have h1 : 0 < 1 - 1 / 8 * rst n v ^ 2 := by nlinarith [sq_rst_le n v]
      simp only [hf]
      rw [lr_succ, lr_succ, lr_dep n _ _ (flp_agr n v), rst_flp, Real.sqrt_mul (lr_pos n v).le,
        Real.sqrt_mul (lr_pos n v).le, ← add_div, ← mul_add, Pq_succ, ← sub_eq_add_neg,
        mul_div_assoc', div_le_div_iff₀ (mul_pos (hP n v) h1) (hP n v)]
      have h2 := mul_le_mul_of_nonneg_left (sqrt_step (abs_rst n v))
        (mul_nonneg (Real.sqrt_nonneg (lr n v)) (hP n v).le)
      linarith
  filter_upwards [hc] with v ⟨y, hy⟩ ⟨c, hc0, hc⟩
  obtain ⟨B, hB⟩ := hy.bddAbove_range
  have hsc : 0 < √c := Real.sqrt_pos.2 hc0
  have hs := (Real.continuous_sqrt.tendsto c).comp hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually_const_lt (half_lt_self hsc))
  have hlow : ∀ n, N ≤ n → √c / 2 ≤ B * Pq (1 / 8) n v := fun n hn => by
    have h1 := hB ⟨n, rfl⟩
    simp only at h1
    rw [div_le_iff₀ (hP n v)] at h1
    exact (hN n hn).le.trans h1
  have hBpos : 0 < B := by
    have := hlow N le_rfl
    by_contra h
    nlinarith [hP N v]
  refine summable_of_sum_range_le (c := 8 * Real.log (B / (√c / 2))) (fun n => sq_nonneg _) fun n => ?_
  have hexp : ∀ m, Pq (1 / 8) m v ≤ Real.exp (-(1 / 8 * ∑ j ∈ Finset.range m, rst j v ^ 2)) := fun m => by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => by nlinarith [sq_rst_le j v]) fun j _ => ?_
    have := Real.add_one_le_exp (-(1 / 8 * rst j v ^ 2)); linarith
  have hm := hlow (max n N) (le_max_right _ _)
  have h2 : √c / 2 ≤ B * Real.exp (-(1 / 8 * ∑ j ∈ Finset.range (max n N), rst j v ^ 2)) :=
    hm.trans (mul_le_mul_of_nonneg_left (hexp _) hBpos.le)
  have h3 : ∑ j ∈ Finset.range n, rst j v ^ 2 ≤ ∑ j ∈ Finset.range (max n N), rst j v ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (le_max_left _ _))
      fun _ _ _ => sq_nonneg _
  have h4 : 1 / 8 * ∑ j ∈ Finset.range (max n N), rst j v ^ 2 ≤ Real.log (B / (√c / 2)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    rw [Real.exp_neg] at h2
    have := Real.exp_pos (1 / 8 * ∑ j ∈ Finset.range (max n N), rst j v ^ 2)
    rw [← div_eq_mul_inv, le_div_iff₀ this] at h2
    linarith
  linarith

/-- Almost surely, ratios tending to `0` force `Σ s_n² = ∞`. -/
lemma not_summable_of_zero : ∀ᵐ v ∂fm, Tendsto (fun n => lr n v) atTop (𝓝 0) →
    ¬ Summable fun n => rst n v ^ 2 := by
  have hP := fun n v => Pq_pos (c := 1) (by norm_num) le_rfl n v
  have hc := superm_conv (X := fun n v => Pq 1 n v / lr n v)
    (fun n v w h => by simp only [lr_dep n v w h, Pq_dep _ n v w h])
    (fun n v => div_nonneg (hP n v).le (lr_pos n v).le) fun n v => by
      have hf : Pq 1 (n + 1) (flp n v) = Pq 1 (n + 1) v := by
        rw [Pq_succ, Pq_succ, rst_flp, neg_sq, Pq_dep _ n _ _ (flp_agr n v)]
      obtain ⟨h1, h2⟩ := abs_le.1 (abs_rst n v)
      have h3 : (1 + rst n v) ≠ 0 := by linarith
      have h4 : (1 - rst n v) ≠ 0 := by linarith
      have h5 := (lr_pos n v).ne'
      simp only [hf]
      rw [lr_succ, lr_succ, lr_dep n _ _ (flp_agr n v), rst_flp, Pq_succ, ← sub_eq_add_neg]
      refine le_of_eq ?_
      field_simp; ring
  filter_upwards [hc] with v ⟨y, hy⟩ hz hs
  obtain ⟨B, hB⟩ := hy.bddAbove_range
  set T := ∑' n, rst n v ^ 2
  have hq : ∀ n, Real.exp (-(2 * T)) ≤ Pq 1 n v := fun n => by
    have h1 : ∑ j ∈ Finset.range n, rst j v ^ 2 ≤ T :=
      hs.sum_le_tsum _ fun _ _ => sq_nonneg _
    refine (Real.exp_le_exp.2 (show -(2 * T) ≤ ∑ j ∈ Finset.range n, -(2 * rst j v ^ 2) by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; linarith)).trans ?_
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j _ => ?_
    have h2 := Real.add_one_le_exp (2 * rst j v ^ 2)
    have h3 := sq_rst_le j v
    have h4 := sq_nonneg (rst j v)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 1 * rst j v ^ 2 by linarith)
    nlinarith
  have hB' : ∀ n, Real.exp (-(2 * T)) ≤ B * lr n v := fun n => by
    have h1 := hB ⟨n, rfl⟩
    simp only at h1
    rw [div_le_iff₀ (lr_pos n v)] at h1
    exact (hq n).trans h1
  have := ge_of_tendsto' (hz.const_mul B) hB'
  rw [mul_zero] at this
  exact absurd this (not_le.2 (Real.exp_pos _))

/-- `Σ_n (ω_n/L_n)² < ∞`. -/
def SqS (v : R) : Prop := Summable fun n => ((d (Wt v n) : ℝ) / LL n v) ^ 2

lemma SqS_iff (v : R) : SqS v ↔ Summable fun n => rst n v ^ 2 := by
  rw [SqS, ← summable_nat_add_iff 1, ← summable_mul_left_iff (show (1 / 9 : ℝ) ≠ 0 by norm_num)]
  refine summable_congr fun n => ?_
  rw [rst_eq]; ring

/-- **Theorem 17(d).** -/
theorem theorem17d : (nms ≪ fms ↔ fm {v | SqS v} ≠ 0) ∧ (nms ≪ fms ↔ fm {v | SqS v} = 1) := by
  have h1 : nms ≪ fms → fm {v | SqS v} = 1 := fun h => by
    have hac := nms_ac_iff.1 h
    have hac' := fms_ac_iff.1 (theorem17b.2 h)
    have : ∀ᵐ v ∂fm, SqS v := by
      filter_upwards [summable_of_pos, lr_tendsto_density hac, hac' (Measure.rnDeriv_pos hac),
        Measure.rnDeriv_lt_top nm fm] with v h1 h2 h3 h4
      exact (SqS_iff v).2 (h1 ⟨_, ENNReal.toReal_pos h3.ne' h4.ne, h2⟩)
    rw [measure_congr (eventuallyEqSet_univ.2 this), measure_univ]
  have h2 : ¬ nms ≪ fms → fm {v | SqS v} = 0 := fun h => by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [not_summable_of_zero, lr_tendsto_zero (sing_of_not_ac h)] with v h1 h2 h3
    exact h1 h2 ((SqS_iff v).1 h3)
  refine ⟨⟨fun h => by rw [h1 h]; simp, fun h => ?_⟩, h1, fun h => ?_⟩
  · by_contra h3; exact h (h2 h3)
  · by_contra h3; rw [h2 h3] at h; simp at h

/-! ### The second-moment condition -/

lemma Wt_dep (n : ℕ) : DepN n fun v => Wt v n := fun _ _ h => DZ.Wt_congr h

lemma lr_diff (n : ℕ) (v : R) :
    lr (n + 1) v = lr n v + d (Wt v (n + 1)) / (4 * (3 / 2) ^ (n + 1)) := by
  rw [lr, lr, LL_succ_real (n + 1), pow_succ]; field_simp; ring

/-- `E[l_{n+1}²] = E[l_n²] + E[ω²]/(16 q^{2(n+1)})`. -/
lemma lr_sq_step (n : ℕ) : ∫ v, lr (n + 1) v ^ 2 ∂fm = ∫ v, lr n v ^ 2 ∂fm +
    1 / 16 * ((∫ v, (d (Wt v (n + 1)) : ℝ) ^ 2 ∂fm) * (4 / 9) ^ (n + 1)) := by
  set D : R → ℝ := fun v => lr (n + 1) v - lr n v with hD
  have hDd : DepN (n + 1) D := fun v w h => by
    simp only [hD, lr_dep (n + 1) v w h, lr_dep n v w (h.mono n.le_succ)]
  have hDf : ∀ v, D (flp n v) = - D v := fun v => by
    simp only [hD, lr_dep n _ _ (flp_agr n v)]; linarith [lr_flp n v]
  have hGd : DepN (n + 1) fun v => 2 * lr n v * D v := fun v w h => by
    simp only [hDd v w h, lr_dep n v w (h.mono n.le_succ)]
  have h0 : ∫ v, 2 * lr n v * D v ∂fm = 0 := by
    have := setIntegral_flp (n := n) (S := univ) MeasurableSet.univ (hGd.integrable (μ := fm))
    simp only [setIntegral_univ, hDf, lr_dep n _ _ (flp_agr n _), mul_neg, add_neg_cancel,
      integral_zero] at this
    linarith
  have hsq : ∀ (m : ℕ) (X : R → ℝ), DepN m X → DepN m fun v => X v ^ 2 := fun m X h v w e => by
    simp only [h v w e]
  have e1 : ∀ v, lr (n + 1) v ^ 2 = lr n v ^ 2 + 2 * lr n v * D v + D v ^ 2 := fun v => by
    simp only [hD]; ring
  have e2 : ∀ v, D v ^ 2 = 1 / 16 * (4 / 9) ^ (n + 1) * (d (Wt v (n + 1)) : ℝ) ^ 2 := fun v => by
    simp only [hD, lr_diff]
    rw [add_sub_cancel_left, div_pow, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
      show ((4 : ℝ) / 9) = ((3 / 2) ^ 2)⁻¹ by norm_num, inv_pow]
    field_simp; ring
  simp only [e1]
  rw [integral_add (f := fun v => lr n v ^ 2 + 2 * lr n v * D v) (g := fun v => D v ^ 2)
    ((hsq _ _ (lr_dep n)).integrable.add hGd.integrable) (hsq _ _ hDd).integrable,
    integral_add (hsq _ _ (lr_dep n)).integrable hGd.integrable, h0, add_zero]
  simp only [e2]
  rw [integral_const_mul]; ring

/-- **Theorem 17(d), sufficient condition:** `Σ E[ω_n²] (4/9)ⁿ < ∞` gives `ν ≪ 𝔪`. -/
theorem theorem17d_suff
    (h : Summable fun n : ℕ => (∫ v, (d (Wt v n) : ℝ) ^ 2 ∂fm) * (4 / 9) ^ n) : nms ≪ fms := by
  rw [nms_ac_iff]
  set M : ℕ → ℝ := fun n => (∫ v, (d (Wt v n) : ℝ) ^ 2 ∂fm) * (4 / 9) ^ n with hM
  have hM0 : ∀ n, 0 ≤ M n := fun n =>
    mul_nonneg (integral_nonneg fun v => sq_nonneg _) (by positivity)
  set C := 1 + ∑' n, M n with hC
  have hC1 : 0 ≤ C := by have := tsum_nonneg (L := .unconditional ℕ) hM0; linarith
  have hb : ∀ n, ∫ v, lr n v ^ 2 ∂fm ≤ C := fun n => by
    have h1 : ∫ v, lr n v ^ 2 ∂fm ≤ 1 + ∑ j ∈ Finset.range (n + 1), M j := by
      induction n with
      | zero => simp only [lr_zero]; simp [hM0 0]
      | succ n ih =>
        rw [lr_sq_step, Finset.sum_range_succ]
        change _ + 1 / 16 * M (n + 1) ≤ _
        linarith [hM0 (n + 1)]
    have := h.sum_le_tsum (Finset.range (n + 1)) fun j _ => hM0 j
    linarith
  have hF : ∀ a : ℝ, 0 < a → ∀ n S, MeasurableSet[Fil n] S →
      nm S ≤ ENNReal.ofReal a * fm S + ENNReal.ofReal (C / a) := fun a ha n S hS => by
    have hsq : Integrable (fun v => lr n v ^ 2) fm :=
      DepN.integrable (n := n) fun v w e => by simp only [lr_dep n v w e]
    have h1 : nm.real S ≤ a * fm.real S + C / a := by
      rw [← nm_Fil_real hS]
      calc ∫ v in S, lr n v ∂fm ≤ ∫ v in S, (a + lr n v ^ 2 / a) ∂fm := by
            refine integral_mono (lr_dep n).integrable.integrableOn
              ((integrable_const a).add (hsq.div_const a)).integrableOn fun v => ?_
            simp only
            rw [← sub_nonneg, show a + lr n v ^ 2 / a - lr n v =
              ((a - lr n v / 2) ^ 2 + 3 / 4 * lr n v ^ 2) / a by field_simp; ring]
            positivity
        _ = a * fm.real S + (∫ v in S, lr n v ^ 2 ∂fm) / a := by
            rw [integral_add (integrable_const a) (hsq.div_const a).integrableOn, setIntegral_const,
              integral_div, smul_eq_mul, mul_comm]
        _ ≤ _ := by
            gcongr
            exact (setIntegral_le_integral hsq (ae_of_all _ fun v => sq_nonneg _)).trans (hb n)
    rw [← ENNReal.ofReal_toReal (measure_ne_top nm S), ← ENNReal.ofReal_toReal (measure_ne_top fm S),
      ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  refine Measure.AbsolutelyContinuous.mk fun S _ hS => ?_
  have key : ∀ a : ℝ, 0 < a → nm S ≤ ENNReal.ofReal ((1 + C) / a) := fun a ha => by
    obtain ⟨U, h1, h2, h3⟩ := S.exists_isOpen_lt_of_lt (μ := fm) (ENNReal.ofReal (1 / a ^ 2)) (by
      rw [hS]; exact ENNReal.ofReal_pos.2 (by positivity))
    obtain ⟨V, hV, hm, rfl⟩ := open_exhaust h2
    refine (measure_mono h1).trans ?_
    rw [hm.measure_iUnion]
    refine iSup_le fun m => (hF a ha m _ (hV m)).trans ?_
    calc _ ≤ ENNReal.ofReal a * ENNReal.ofReal (1 / a ^ 2) + ENNReal.ofReal (C / a) := by
          gcongr; exact (measure_mono (subset_iUnion V m)).trans h3.le
      _ = _ := by
          rw [← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 + C) / n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (1 + C))
    rwa [ENNReal.ofReal_zero] at this
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto hlim ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn using key n (by exact_mod_cast hn)

end Ray
end DZ
end Kol
