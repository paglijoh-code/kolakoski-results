import KolakoskiCore.DZDens

/-!
# dekking-zero-one §10.9: Theorem 17 (b), (a)

`theorem17b`: the length measure `ν` and the fair measure `𝔪` are equivalent or mutually singular.
`theorem17a`: `sup_n ℓ₊(n)/ℓ₋(n) = ess sup h / ess inf h`, `h = dν/d𝔪`, or `∞` when `ν` has no
density; the rates as exponential rates of the largest and least cylinder values of `ν̃`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal NNReal

instance rayLeb (μ η : Measure R) [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    μ.HaveLebesgueDecomposition η := Measure.haveLebesgueDecomposition_of_finiteMeasure

/-! ### Dichotomy for stationary laws -/

lemma Sys_ac {p q : ℕ → ℝ≥0∞} {μ η : Measure R} (hq : Sys q η = η) (h0 : ∀ j, q j ≠ 0)
    (h : μ ≪ η) : Sys p μ ≪ η := by
  refine Measure.AbsolutelyContinuous.mk fun S hS h1 => ?_
  rw [← hq, Sys_apply _ _ hS, add_eq_zero, tsum_eq_zero_iff, tsum_eq_zero_iff] at h1
  rw [Sys_apply _ _ hS, add_eq_zero, tsum_eq_zero_iff, tsum_eq_zero_iff]
  exact ⟨fun j => by rw [h ((mul_eq_zero.1 (h1.1 j)).resolve_left (h0 j)), mul_zero],
    fun j => by rw [h ((mul_eq_zero.1 (h1.2 j)).resolve_left (h0 j)), mul_zero]⟩

lemma Sys_add (p : ℕ → ℝ≥0∞) (μ η : Measure R) : Sys p (μ + η) = Sys p μ + Sys p η := by
  ext S hS
  rw [add_apply, Sys_apply _ _ hS, Sys_apply _ _ hS, Sys_apply _ _ hS]
  simp only [add_apply, mul_add, tsum_add]
  abel

lemma Sys_smul (p : ℕ → ℝ≥0∞) (c : ℝ≥0∞) (μ : Measure R) : Sys p (c • μ) = c • Sys p μ := by
  ext S hS
  rw [smul_apply, Sys_apply _ _ hS, Sys_apply _ _ hS, smul_eq_mul, mul_add,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  simp only [smul_apply, smul_eq_mul, mul_left_comm]

lemma Sys_univ {p : ℕ → ℝ≥0∞} (hp : ∑' j, p j = 2⁻¹) (μ : Measure R) :
    Sys p μ univ = μ univ := by
  rw [Sys_apply _ _ MeasurableSet.univ]
  simp only [preimage_univ, ENNReal.tsum_mul_right, hp]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

lemma wq_sum {c q : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ q) (h1 : q < 1) (h2 : c * q / (1 - q) = 1 / 2) :
    ∑' j, wq c q j = 2⁻¹ := by
  have := wq_tail hc h0 h1 0
  simp only [add_zero, zero_add, pow_one, h2] at this
  rw [this, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num

lemma pF_sum : ∑' j, pF j = 2⁻¹ := wq_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma pL_sum : ∑' j, pL j = 2⁻¹ := wq_sum (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma wq_ne {c q : ℝ} (hc : 0 < c) (h0 : 0 < q) (j : ℕ) : wq c q j ≠ 0 := by
  rw [wq, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
lemma pF_ne (j : ℕ) : pF j ≠ 0 := wq_ne (by norm_num) (by norm_num) j
lemma pL_ne (j : ℕ) : pL j ≠ 0 := wq_ne (by norm_num) (by norm_num) j

/-- A stationary probability is absolutely continuous or singular, with respect to any probability
that is stationary for a system with positive weights. -/
theorem dich {p q : ℕ → ℝ≥0∞} {μ η : Measure R} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    (hp : ∑' j, p j = 2⁻¹) (hμ : Sys p μ = μ) (hq : Sys q η = η) (h0 : ∀ j, q j ≠ 0) :
    μ ≪ η ∨ μ ⟂ₘ η := by
  set a := η.withDensity (μ.rnDeriv η) with ha
  set s := μ.singularPart η with hs
  have hadd : μ = s + a := μ.haveLebesgueDecomposition_add η
  have hac : a ≪ η := withDensity_absolutelyContinuous _ _
  have hle : a ≤ μ := by
    rw [hadd]; exact Measure.le_add_left le_rfl
  have hfin : IsFiniteMeasure a := isFiniteMeasure_of_le μ hle
  obtain ⟨N, hN, h1, h2⟩ := Measure.mutuallySingular_singularPart μ η
  have hS : Sys p a ≤ a := by
    refine Measure.le_iff.2 fun S hS => ?_
    have h3 : Sys p a Nᶜ = 0 := Sys_ac hq h0 hac h2
    have h4 : Sys p a (S ∩ N) ≤ μ (S ∩ N) := by
      conv_rhs => rw [← hμ, hadd, Sys_add, add_apply]
      exact le_add_self
    calc Sys p a S ≤ Sys p a (S ∩ N) + Sys p a Nᶜ :=
          (measure_mono fun x hx => by
            by_cases h : x ∈ N
            exacts [Or.inl ⟨hx, h⟩, Or.inr h]).trans (measure_union_le _ _)
      _ ≤ μ (S ∩ N) := by rw [h3, add_zero]; exact h4
      _ = a (S ∩ N) := by
          rw [hadd, add_apply, measure_mono_null inter_subset_right h1, zero_add]
      _ ≤ a S := measure_mono inter_subset_left
  have hfin' : IsFiniteMeasure (Sys p a) := isFiniteMeasure_of_le a hS
  have hst : Sys p a = a := Measure.eq_of_le_of_measure_univ_eq hS (Sys_univ hp a)
  by_cases h : a univ = 0
  · right
    rw [hadd, Measure.measure_univ_eq_zero.1 h, add_zero]
    exact Measure.mutuallySingular_singularPart μ η
  · left
    have hpr : IsProbabilityMeasure ((a univ)⁻¹ • a) := ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩
    rw [Sys_unique hμ (show Sys p ((a univ)⁻¹ • a) = (a univ)⁻¹ • a by rw [Sys_smul, hst])]
    exact hac.smul_left _

/-- **Theorem 17(b)**, on rays. -/
theorem ray_dich : (nm ≪ fm ∧ fm ≪ nm) ∨ nm ⟂ₘ fm := by
  rcases dich pL_sum nm_stat fm_stat pF_ne with h | h
  · refine Or.inl ⟨h, (dich pF_sum fm_stat nm_stat pL_ne).resolve_right fun h' => ?_⟩
    obtain ⟨N, -, h1, h2⟩ := h'
    have h3 := h h1
    have := measure_union_le (μ := nm) N Nᶜ
    rw [union_compl_self, measure_univ, h3, h2] at this
    simp at this
  · exact Or.inr h

/-! ### Rays and states -/

lemma lft_mono {μ η : Measure R} (h : μ ≤ η) : lft μ ≤ lft η := Measure.le_iff.2 fun S hS => by
  rw [lft_apply _ hS, lft_apply _ hS]
  gcongr

lemma lft_smul (c : ℝ≥0∞) (μ : Measure R) : lft (c • μ) = c • lft μ := by
  ext S hS
  rw [smul_apply, lft_apply _ hS, lft_apply _ hS, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← mul_add, mul_left_comm]

lemma nms_le_iff (c : ℝ≥0∞) : nms ≤ c • fms ↔ nm ≤ c • fm := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := lft_mono h; rwa [lft_smul, lft_nms, lft_fms] at this
  · have := Measure.map_mono h measurable_can; rw [Measure.map_smul _ measurable_can.aemeasurable] at this; exact this

lemma le_nms_iff (c : ℝ≥0∞) : c • fms ≤ nms ↔ c • fm ≤ nm := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := lft_mono h; rwa [lft_smul, lft_nms, lft_fms] at this
  · have := Measure.map_mono h measurable_can; rw [Measure.map_smul _ measurable_can.aemeasurable] at this; exact this

lemma lft_ac {μ η : Measure R} (h : μ ≪ η) : lft μ ≪ lft η :=
  Measure.AbsolutelyContinuous.mk fun S hS h1 => by
    rw [lft_apply _ hS, mul_eq_zero, add_eq_zero] at h1 ⊢
    have h2 := h1.resolve_left (by simp)
    exact Or.inr ⟨h h2.1, h h2.2⟩

lemma nms_ac_iff : nms ≪ fms ↔ nm ≪ fm :=
  ⟨fun h => by have := lft_ac h; rwa [lft_nms, lft_fms] at this, fun h => h.map measurable_can⟩
lemma fms_ac_iff : fms ≪ nms ↔ fm ≪ nm :=
  ⟨fun h => by have := lft_ac h; rwa [lft_nms, lft_fms] at this, fun h => h.map measurable_can⟩

lemma nms_sing (h : nm ⟂ₘ fm) : nms ⟂ₘ fms := by
  obtain ⟨N, hN, h1, h2⟩ := h
  have hr : nm (N ∪ rho ⁻¹' N) = 0 := by
    refine measure_union_null h1 ?_
    rw [← Measure.map_apply measurable_rho hN, nm_rho, h1]
  have e : can ⁻¹' (can ⁻¹' (N ∩ rho ⁻¹' N)) = N ∩ rho ⁻¹' N := by
    ext v
    simp only [mem_preimage, can_can, mem_inter_iff]
    rcases can_eq_or v with h | h <;> rw [h]
    rw [rho_rho, and_comm]
  have hm : MeasurableSet (can ⁻¹' (N ∩ rho ⁻¹' N)) := measurable_can (hN.inter (measurable_rho hN))
  refine ⟨can ⁻¹' (N ∩ rho ⁻¹' N), hm, ?_, ?_⟩
  · rw [nms, Measure.map_apply measurable_can hm, e]
    exact measure_mono_null inter_subset_left h1
  · rw [fms, Measure.map_apply measurable_can hm.compl, preimage_compl, e, compl_inter]
    refine measure_union_null h2 ?_
    rw [← preimage_compl, ← Measure.map_apply measurable_rho hN.compl, fm_rho, h2]

/-- **Theorem 17(b).** Either `ν ≪ 𝔪` or `ν ⟂ 𝔪`; and `ν ≪ 𝔪` implies `𝔪 ≪ ν`. -/
theorem theorem17b : (nms ≪ fms ∨ nms ⟂ₘ fms) ∧ (nms ≪ fms → fms ≪ nms) := by
  refine ⟨?_, fun h => ?_⟩
  · rcases ray_dich with h | h
    exacts [Or.inl (nms_ac_iff.2 h.1), Or.inr (nms_sing h)]
  · rcases ray_dich with h' | h'
    · exact fms_ac_iff.2 h'.2
    · have h1 := nms_ac_iff.1 h
      have := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h1 h'
      exact absurd this (IsProbabilityMeasure.ne_zero nm)

lemma sing_of_not_ac (h : ¬ nms ≪ fms) : nm ⟂ₘ fm :=
  ray_dich.resolve_left fun h' => h (nms_ac_iff.2 h'.1)

/-! ### Comparison on cylinders -/

lemma Fil_le {μ η : Measure R} (h : ∀ n v, μ (Cy n v) ≤ η (Cy n v)) {n : ℕ} {S : Set R}
    (hS : MeasurableSet[Fil n] S) : μ S ≤ η S := by
  obtain ⟨T, -, rfl⟩ := hS
  rw [SymbolicDynamics.OneSided.measure_initSeg_preimage,
    SymbolicDynamics.OneSided.measure_initSeg_preimage]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Cy_exw]; exact h _ _

/-- An inequality on cylinders is an inequality of measures. -/
theorem cyl_le {μ η : Measure R} [IsFiniteMeasure η] (h : ∀ n v, μ (Cy n v) ≤ η (Cy n v)) :
    μ ≤ η := by
  have ho : ∀ U : Set R, IsOpen U → μ U ≤ η U := fun U hU => by
    obtain ⟨V, hV, hm, rfl⟩ := open_exhaust hU
    rw [hm.measure_iUnion, hm.measure_iUnion]
    exact iSup_mono fun m => Fil_le h (hV m)
  refine Measure.le_iff.2 fun S _ => le_of_forall_gt fun c hc => ?_
  obtain ⟨U, h1, h2, h3⟩ := S.exists_isOpen_lt_of_lt c hc
  exact ((measure_mono h1).trans (ho U h2)).trans_lt h3

lemma nm_lr (n : ℕ) (v : R) : nm (Cy n v) = ENNReal.ofReal (lr n v) * fm (Cy n v) := by
  rw [fm_Cy, nm_Cy, ← ENNReal.ofReal_mul (lr_pos _ _).le]
  congr 1
  rw [lr, one_div, inv_pow, div_pow]; field_simp

lemma fm_Cy_ne (n : ℕ) (v : R) : fm (Cy n v) ≠ 0 := by
  rw [fm_Cy, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

lemma nm_le_iff {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    nm ≤ c • fm ↔ ∀ n v, ENNReal.ofReal (lr n v) ≤ c := by
  have key : ∀ n v, nm (Cy n v) ≤ (c • fm) (Cy n v) ↔ ENNReal.ofReal (lr n v) ≤ c := fun n v => by
    rw [nm_lr, smul_apply, smul_eq_mul]
    exact ENNReal.mul_le_mul_iff_left (fm_Cy_ne n v) (measure_ne_top _ _)
  have : IsFiniteMeasure (c • fm) := Measure.smul_finite _ hc
  exact ⟨fun h n v => (key n v).1 (h _), fun h => cyl_le fun n v => (key n v).2 (h n v)⟩

lemma le_nm_iff {c : ℝ≥0∞} : c • fm ≤ nm ↔ ∀ n v, c ≤ ENNReal.ofReal (lr n v) := by
  have key : ∀ n v, (c • fm) (Cy n v) ≤ nm (Cy n v) ↔ c ≤ ENNReal.ofReal (lr n v) := fun n v => by
    rw [nm_lr, smul_apply, smul_eq_mul]
    exact ENNReal.mul_le_mul_iff_left (fm_Cy_ne n v) (measure_ne_top _ _)
  exact ⟨fun h n v => (key n v).1 (h _), fun h => cyl_le fun n v => (key n v).2 (h n v)⟩

/-! ### Essential bounds of a density -/

lemma essSup_rn_le {μ η : Measure R} [IsFiniteMeasure μ] [IsFiniteMeasure η] (h : μ ≪ η)
    (c : ℝ≥0∞) : essSup (μ.rnDeriv η) η ≤ c ↔ μ ≤ c • η := by
  have e := Measure.withDensity_rnDeriv_eq μ η h
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [← withDensity_const, ← e]
    refine withDensity_mono ?_
    filter_upwards [ENNReal.ae_le_essSup (μ := η) (μ.rnDeriv η)] with x hx using hx.trans h1
  · refine essSup_le_of_ae_le c (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (Measure.measurable_rnDeriv _ _) fun s hs _ => ?_)
    rw [← withDensity_apply _ hs, e, setLIntegral_const]
    exact h1 s

lemma le_essInf_rn {μ η : Measure R} [IsFiniteMeasure μ] [IsFiniteMeasure η] (h : μ ≪ η)
    (c : ℝ≥0∞) : c ≤ essInf (μ.rnDeriv η) η ↔ c • η ≤ μ := by
  have e := Measure.withDensity_rnDeriv_eq μ η h
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [← withDensity_const, ← e]
    refine withDensity_mono ?_
    filter_upwards [ae_essInf_le (μ := η) (f := μ.rnDeriv η)] with x hx using h1.trans hx
  · refine le_essInf_of_ae_le c (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      measurable_const fun s hs _ => ?_)
    rw [← withDensity_apply (μ.rnDeriv η) hs, e, setLIntegral_const]
    exact h1 s

/-! ### Theorem 17(a) -/

/-- The largest ratio `ν̃[p]/𝔪̃[p]`, `|p| = n`. -/
noncomputable def bx (n : ℕ) : ℝ := lp (n + 1) / (2 * (3 / 2) ^ n)
/-- The least ratio `ν̃[p]/𝔪̃[p]`, `|p| = n`. -/
noncomputable def ax (n : ℕ) : ℝ := lm (n + 1) / (2 * (3 / 2) ^ n)

lemma lr_le_bx (n : ℕ) (v : R) : lr n v ≤ bx n := by
  rw [lr, bx]; gcongr; exact LL_le_lp _ _
lemma ax_le_lr (n : ℕ) (v : R) : ax n ≤ lr n v := by
  rw [lr, ax]; gcongr; exact lm_le_LL _ _
lemma exists_bx (n : ℕ) : ∃ v, lr n v = bx n := by
  obtain ⟨v, hv⟩ := exists_LL_lp (n + 1); exact ⟨v, by rw [lr, hv, bx]⟩
lemma exists_ax (n : ℕ) : ∃ v, lr n v = ax n := by
  obtain ⟨v, hv⟩ := exists_LL_lm (n + 1); exact ⟨v, by rw [lr, hv, ax]⟩
lemma ax_pos (n : ℕ) : 0 < ax n := by obtain ⟨v, hv⟩ := exists_ax n; rw [← hv]; exact lr_pos n v
lemma bx_pos (n : ℕ) : 0 < bx n := by obtain ⟨v, hv⟩ := exists_bx n; rw [← hv]; exact lr_pos n v

lemma bx_mono : Monotone bx := monotone_nat_of_le_succ fun n => by
  obtain ⟨v, hv⟩ := exists_bx n
  have := lr_flp n v
  linarith [lr_le_bx (n + 1) v, lr_le_bx (n + 1) (flp n v)]
lemma ax_anti : Antitone ax := antitone_nat_of_succ_le fun n => by
  obtain ⟨v, hv⟩ := exists_ax n
  have := lr_flp n v
  linarith [ax_le_lr (n + 1) v, ax_le_lr (n + 1) (flp n v)]

lemma bx_zero : bx 0 = 1 := by obtain ⟨v, hv⟩ := exists_bx 0; rw [← hv, lr_zero]
lemma ax_zero : ax 0 = 1 := by obtain ⟨v, hv⟩ := exists_ax 0; rw [← hv, lr_zero]

lemma essSup_eq (h : nms ≪ fms) :
    essSup (nms.rnDeriv fms) fms = ⨆ n, ENNReal.ofReal (bx n) := by
  refine eq_of_forall_ge_iff fun c => ?_
  rw [essSup_rn_le h, nms_le_iff]
  by_cases hc : c = ⊤
  · subst hc
    simp only [le_top, iff_true]
    refine Measure.le_iff.2 fun S _ => ?_
    rw [smul_apply, smul_eq_mul]
    by_cases h0 : fm S = 0
    · rw [nms_ac_iff.1 h h0]; exact zero_le
    · rw [ENNReal.top_mul h0]; exact le_top
  rw [nm_le_iff hc, iSup_le_iff]
  refine forall_congr' fun n => ⟨fun h => ?_, fun h v =>
    (ENNReal.ofReal_le_ofReal (lr_le_bx n v)).trans h⟩
  obtain ⟨v, hv⟩ := exists_bx n; rw [← hv]; exact h v

lemma essInf_eq (h : nms ≪ fms) :
    essInf (nms.rnDeriv fms) fms = ⨅ n, ENNReal.ofReal (ax n) := by
  refine eq_of_forall_le_iff fun c => ?_
  rw [le_essInf_rn h, le_nms_iff, le_nm_iff, le_iInf_iff]
  refine forall_congr' fun n => ⟨fun h => ?_, fun h v =>
    h.trans (ENNReal.ofReal_le_ofReal (ax_le_lr n v))⟩
  obtain ⟨v, hv⟩ := exists_ax n; rw [← hv]; exact h v

lemma ratio_sup : ⨆ n, ENNReal.ofReal ((lp n : ℝ) / lm n) =
    (⨆ n, ENNReal.ofReal (bx n)) / ⨅ n, ENNReal.ofReal (ax n) := by
  have h1 : ∀ n, ENNReal.ofReal ((lp (n + 1) : ℝ) / lm (n + 1)) =
      ENNReal.ofReal (bx n) * (ENNReal.ofReal (ax n))⁻¹ := fun n => by
    rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (ax_pos n), bx, ax,
      div_div_div_cancel_right₀ (by positivity)]
  have h2 : ⨆ n, ENNReal.ofReal ((lp n : ℝ) / lm n) =
      ⨆ n, ENNReal.ofReal (bx n) * (ENNReal.ofReal (ax n))⁻¹ := by
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
    · cases n with
      | zero =>
        refine le_trans (le_of_eq ?_) (le_iSup _ 0)
        rw [bx_zero, ax_zero, lp_zero, lm_zero]; norm_num
      | succ n => rw [h1]; exact le_iSup (fun n => ENNReal.ofReal (bx n) * (ENNReal.ofReal (ax n))⁻¹) n
    · rw [← h1]; exact le_iSup (fun n => ENNReal.ofReal ((lp n : ℝ) / lm n)) (n + 1)
  rw [h2, div_eq_mul_inv, ENNReal.inv_iInf, ENNReal.iSup_mul]
  refine le_antisymm (iSup_mono fun n => ?_) (iSup_le fun i => ?_)
  · gcongr; exact le_iSup (fun n => (ENNReal.ofReal (ax n))⁻¹) n
  · rw [ENNReal.mul_iSup]
    refine iSup_le fun j => le_trans ?_ (le_iSup _ (max i j))
    gcongr
    exacts [bx_mono (le_max_left _ _), ax_anti (le_max_right _ _)]

/-- **Theorem 17(a), first part.** -/
theorem theorem17a :
    (nms ≪ fms → ⨆ n, ENNReal.ofReal ((lp n : ℝ) / lm n) =
      essSup (nms.rnDeriv fms) fms / essInf (nms.rnDeriv fms) fms) ∧
    (¬ nms ≪ fms → ⨆ n, ENNReal.ofReal ((lp n : ℝ) / lm n) = ⊤) := by
  refine ⟨fun h => by rw [ratio_sup, essSup_eq h, essInf_eq h], fun h => ?_⟩
  obtain ⟨v, hv⟩ := (lr_tendsto_zero (sing_of_not_ac h)).exists
  have h0 : ⨅ n, ENNReal.ofReal (ax n) = 0 := by
    refine nonpos_iff_eq_zero.1 ?_
    have := ENNReal.tendsto_ofReal hv
    rw [ENNReal.ofReal_zero] at this
    exact ge_of_tendsto' this fun n =>
      (iInf_le _ n).trans (ENNReal.ofReal_le_ofReal (ax_le_lr n v))
  rw [ratio_sup, h0]
  refine ENNReal.div_zero fun h1 => ?_
  have := le_iSup (fun n => ENNReal.ofReal (bx n)) 0
  rw [h1, bx_zero] at this; simp at this

/-- `log ℓ(n+1)/n` has the limit of `log ℓ(n)/n`. -/
lemma log_shift {l : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => (l n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 c)) (h0 : ∀ n, 1 ≤ l n) :
    Tendsto (fun n : ℕ => Real.log (l (n + 1)) / n) atTop (𝓝 (Real.log c)) := by
  have h1 := (h.log hc.ne').comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h3 := h1.mul h2
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h4 : (n : ℝ) ≠ 0 := by positivity
  have h5 : (0 : ℝ) < l (n + 1) := by exact_mod_cast h0 (n + 1)
  simp only [Function.comp]
  rw [Real.log_rpow h5]; push_cast; field_simp

lemma nm_real (n : ℕ) (v : R) : nm.real (Cy n v) = LL (n + 1) v / (2 * 3 ^ n) := by
  rw [Measure.real, nm_Cy, ENNReal.toReal_ofReal (by positivity)]

lemma sSup_cyl (n : ℕ) :
    sSup (range fun v => nm.real (Cy n v)) = lp (n + 1) / (2 * 3 ^ n) := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_LL_lp (n + 1); exact ⟨v, by simp only [nm_real, hv]⟩
  · rintro _ ⟨v, rfl⟩
    simp only [nm_real]; gcongr; exact LL_le_lp _ _
lemma sInf_cyl (n : ℕ) :
    sInf (range fun v => nm.real (Cy n v)) = lm (n + 1) / (2 * 3 ^ n) := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_LL_lm (n + 1); exact ⟨v, by simp only [nm_real, hv]⟩
  · rintro _ ⟨v, rfl⟩
    simp only [nm_real]; gcongr; exact lm_le_LL _ _

lemma log_norm {l : ℕ → ℕ} {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (h : Tendsto (fun n : ℕ => (l n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 c)) (h0 : ∀ n, 1 ≤ l n) :
    Tendsto (fun n : ℕ => Real.log (l (n + 1) / (2 * b ^ n)) / n) atTop
      (𝓝 (Real.log c - Real.log b)) := by
  have h1 := ((log_shift hc h h0).sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))).sub_const
    (Real.log b)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h4 : (n : ℝ) ≠ 0 := by positivity
  have h5 : (0 : ℝ) < l (n + 1) := by exact_mod_cast h0 (n + 1)
  rw [Real.log_div h5.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp; ring

lemma lamP_pos : 0 < lamP := by linarith [rate_bounds.2.2.1]
lemma lamM_pos : 0 < lamM := by linarith [rate_bounds.1]

/-- **Theorem 17(a), rates.** -/
theorem theorem17a_rates :
    Tendsto (fun n : ℕ => Real.log 3 + Real.log (sSup (range fun v => nm.real (Cy n v))) / n) atTop
      (𝓝 (Real.log lamP)) ∧
    Tendsto (fun n : ℕ => Real.log 3 + Real.log (sInf (range fun v => nm.real (Cy n v))) / n) atTop
      (𝓝 (Real.log lamM)) := by
  constructor
  · have := (log_norm lamP_pos (b := 3) (by norm_num) tendsto_lp one_le_lp).const_add (Real.log 3)
    simp only [sSup_cyl]; convert this using 2; ring
  · have := (log_norm lamM_pos (b := 3) (by norm_num) tendsto_lm one_le_lm).const_add (Real.log 3)
    simp only [sInf_cyl]; convert this using 2; ring

lemma two_pow_nm (n : ℕ) (v : R) : 2 ^ n * nm.real (Cy n v) = lr n v := by
  rw [nm_real, lr, div_pow]; field_simp

/-- **Theorem 17(a), equal rates:** `max_{|p| = n} |log(2ⁿ ν̃[p])| = o(n)`. -/
theorem theorem17a_equal : lamM = lamP ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ v, |Real.log (2 ^ n * nm.real (Cy n v))| ≤ ε * n := by
  simp only [two_pow_nm]
  have hP := log_norm lamP_pos (b := 3 / 2) (by norm_num) tendsto_lp one_le_lp
  have hM := log_norm lamM_pos (b := 3 / 2) (by norm_num) tendsto_lm one_le_lm
  have hb := rate_bounds
  constructor
  · intro h ε hε
    have e1 : lamP = 3 / 2 := by linarith [hb.2.1, hb.2.2.1]
    have e2 : lamM = 3 / 2 := by linarith [hb.2.1, hb.2.2.1]
    rw [e1, sub_self] at hP; rw [e2, sub_self] at hM
    filter_upwards [hP.eventually_lt_const hε, hM.eventually_const_lt (neg_lt_zero.2 hε),
      eventually_gt_atTop 0] with n h1 h2 hn v
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_lt_iff₀ hn'] at h1; rw [lt_div_iff₀ hn'] at h2
    rw [abs_le]
    have h3 := Real.log_le_log (lr_pos n v) (lr_le_bx n v)
    have h4 := Real.log_le_log (ax_pos n) (ax_le_lr n v)
    rw [bx] at h3; rw [ax] at h4
    constructor <;> linarith
  · intro h
    have key : ∀ {l : ℕ → ℕ} {c : ℝ}, 0 < c →
        Tendsto (fun n : ℕ => Real.log (l (n + 1) / (2 * (3 / 2 : ℝ) ^ n)) / n) atTop
          (𝓝 (Real.log c - Real.log (3 / 2))) →
        (∀ n, ∃ v, lr n v = l (n + 1) / (2 * (3 / 2 : ℝ) ^ n)) → c = 3 / 2 := by
      intro l c hc hl he
      have h1 : Tendsto (fun n : ℕ => Real.log (l (n + 1) / (2 * (3 / 2 : ℝ) ^ n)) / n) atTop
          (𝓝 0) := by
        rw [Metric.tendsto_atTop']
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (by linarith))
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨v, hv⟩ := he n
        have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le N).trans_lt hn
        rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn', div_lt_iff₀ hn', ← hv]
        have := hN n hn.le v
        nlinarith
      have h2 := tendsto_nhds_unique hl h1
      exact Real.log_injOn_pos (mem_Ioi.2 hc) (mem_Ioi.2 (by norm_num)) (by linarith)
    rw [key lamM_pos hM exists_ax, key lamP_pos hP exists_bx]

end Ray
end DZ
end Kol
