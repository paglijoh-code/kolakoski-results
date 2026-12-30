import HdPhi
import Mathlib.Probability.Martingale.Convergence

/-!
# measures/history-density, Theorem 4 (b): ratios of two laws along longer and longer words

`ratio_lim`: for finite measures P and η on rows and P-almost every y, the ratio η[y₀…y_{n−1}]/P[y₀…y_{n−1}] has a
finite limit as n → ∞ (Lévy's upward theorem for the density of P with respect to P + η).
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology
open TT hiding rs
open scoped ENNReal

/-- The first n letters. -/
def fw (n : ℕ) (y : ℤ → Bool) : Fin n → Bool := fun i => y i
lemma measurable_fw (n : ℕ) : Measurable (fw n) := .of_eval fun i => measurable_pi_apply (i:ℤ)

lemma fw_iff (n : ℕ) (x y : ℤ → Bool) : fw n x = fw n y ↔ Cp.pw n x = Cp.pw n y := by
  show _ ↔ wd x 0 n = wd y 0 n
  unfold wd
  rw [List.ofFn_inj]
  refine ⟨fun h => funext fun i => ?_,fun h => funext fun i => ?_⟩
  · have := congrFun h i; simpa [fw] using this
  · have := congrFun h i; simpa [fw] using this

/-- The events of the first n letters. -/
def Fw : Filtration ℕ (inferInstance : MeasurableSpace (ℤ → Bool)) where
  seq n := MeasurableSpace.comap (fw n) ⊤
  mono' n m h := by
    rintro _ ⟨U,_,rfl⟩
    exact ⟨{w | (fun i : Fin n => w ⟨i,i.2.trans_le h⟩) ∈ U},trivial,rfl⟩
  le' n := by
    rintro _ ⟨U,_,rfl⟩
    exact measurable_fw n (Set.toFinite U).measurableSet

/-- The mass of the word of length n at y. -/
noncomputable def wm (μ : Measure (ℤ → Bool)) (n : ℕ) (y : ℤ → Bool) : ℝ := μ.real (fw n ⁻¹' {fw n y})

lemma wm_nonneg (μ : Measure (ℤ → Bool)) (n : ℕ) (y : ℤ → Bool) : 0 ≤ wm μ n y := measureReal_nonneg

variable {P η : Measure (ℤ → Bool)} [IsFiniteMeasure P] [IsFiniteMeasure η]

lemma int_fw (μ : Measure (ℤ → Bool)) [IsFiniteMeasure μ] (n : ℕ) (U : Set (Fin n → Bool)) (h : (Fin n → Bool) → ℝ) :
    ∫ y in fw n ⁻¹' U, h (fw n y) ∂μ = ∑ w, μ.real (fw n ⁻¹' {w})*U.indicator h w := by
  have mU : MeasurableSet U := (Set.toFinite U).measurableSet
  have e : (fw n ⁻¹' U).indicator (fun y => h (fw n y)) = fun y => U.indicator h (fw n y) := rfl
  rw [← integral_indicator (measurable_fw n mU),e,
    ← integral_map (φ := fw n) (f := U.indicator h) (measurable_fw n).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable,integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_measureReal_apply (measurable_fw n) (measurableSet_singleton w),smul_eq_mul]

lemma ratio_cond (n : ℕ) : (fun y => wm P n y/wm (P+η) n y) =ᵐ[P+η]
    (P+η)[fun y => (P.rnDeriv (P+η) y).toReal | Fw n] := by
  have ac : P ≪ P+η := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have mf : Measurable[Fw n] fun y => wm P n y/wm (P+η) n y := by
    have a : Measurable[Fw n] (fw n) := fun U _ => ⟨U,trivial,rfl⟩
    have b : Measurable fun w : Fin n → Bool => P.real (fw n ⁻¹' {w})/(P+η).real (fw n ⁻¹' {w}) := .of_discrete
    exact b.comp a
  have bd : Integrable (fun y => wm P n y/wm (P+η) n y) (P+η) := by
    refine .of_bound (mf.mono (Fw.le n) le_rfl).aestronglyMeasurable 1 (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (wm_nonneg _ _ _) (wm_nonneg _ _ _))]
    refine div_le_one_of_le₀ ?_ (wm_nonneg _ _ _)
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_add_right le_rfl _)
  refine ae_eq_condExp_of_forall_setIntegral_eq (Fw.le n) Measure.integrable_toReal_rnDeriv
    (fun S _ _ => bd.integrableOn) (fun S hS _ => ?_) mf.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨U,-,rfl⟩ := hS
  have mU : MeasurableSet (fw n ⁻¹' U) := measurable_fw n (Set.toFinite U).measurableSet
  rw [Measure.setIntegral_toReal_rnDeriv ac]
  have a := int_fw (P+η) n U fun w => P.real (fw n ⁻¹' {w})/(P+η).real (fw n ⁻¹' {w})
  have b := int_fw P n U fun _ => 1
  rw [setIntegral_const,smul_eq_mul,mul_one] at b
  refine a.trans (Eq.trans (Finset.sum_congr rfl fun w _ => ?_) b.symm)
  by_cases c : w ∈ U
  · rw [indicator_of_mem c,indicator_of_mem c,mul_one]
    by_cases z : (P+η).real (fw n ⁻¹' {w}) = 0
    · rw [z,zero_mul]
      exact ((measureReal_eq_zero_iff).2 (ac ((measureReal_eq_zero_iff).1 z))).symm
    · field_simp
  · rw [indicator_of_notMem c,indicator_of_notMem c,mul_zero,mul_zero]

theorem ratio_lim : ∀ᵐ y ∂P, ∃ L : ℝ, Tendsto (fun n => wm η n y/wm P n y) atTop (𝓝 L) := by
  have ac : P ≪ P+η := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  let g : (ℤ → Bool) → ℝ := fun y => (P.rnDeriv (P+η) y).toReal
  let G : (ℤ → Bool) → ℝ := (P+η)[g | ⨆ n, Fw n]
  have le : ⨆ n, Fw n ≤ (inferInstance : MeasurableSpace (ℤ → Bool)) := iSup_le fun n => Fw.le n
  have t : ∀ᵐ y ∂(P+η), Tendsto (fun n => wm P n y/wm (P+η) n y) atTop (𝓝 (G y)) := by
    filter_upwards [tendsto_ae_condExp (μ := P+η) (ℱ := Fw) g,ae_all_iff.2 (ratio_cond (P := P) (η := η))] with y a b
    exact a.congr fun n => (b n).symm
  have m : Measurable[⨆ n, Fw n] G := stronglyMeasurable_condExp.measurable
  have mG : MeasurableSet[⨆ n, Fw n] {y | G y ≤ 0} := m measurableSet_Iic
  have pos : ∀ᵐ y ∂P, 0 < G y := by
    have e : P.real {y | G y ≤ 0} = ∫ y in {y | G y ≤ 0}, G y ∂(P+η) := by
      rw [setIntegral_condExp le Measure.integrable_toReal_rnDeriv mG,Measure.setIntegral_toReal_rnDeriv ac]
    have l : ∫ y in {y | G y ≤ 0}, G y ∂(P+η) ≤ 0 := setIntegral_nonpos (le _ mG) fun y h => h
    have z : P.real {y | G y ≤ 0} = 0 := le_antisymm (e.trans_le l) measureReal_nonneg
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 z)] with y h
    exact not_le.1 h
  filter_upwards [ac.ae_le t,pos] with y a b
  refine ⟨(G y)⁻¹-1,((a.inv₀ b.ne').sub_const 1).congr' ?_⟩
  filter_upwards [a.eventually (lt_mem_nhds b)] with n h
  have p : wm P n y ≠ 0 := fun z => by rw [z,zero_div] at h; exact lt_irrefl _ h
  have s : wm (P+η) n y = wm P n y+wm η n y := measureReal_add_apply
  rw [inv_div,s,add_div,div_self p]; ring

/-- Almost every y sees words of positive mass only. -/
lemma wm_pos : ∀ᵐ y ∂P, ∀ n, 0 < wm P n y := by
  refine ae_all_iff.2 fun n => ?_
  have a : ∀ᵐ y ∂P, ∀ w : Fin n → Bool, fw n y = w → 0 < P.real (fw n ⁻¹' {w}) := by
    refine ae_all_iff.2 fun w => ?_
    by_cases c : P.real (fw n ⁻¹' {w}) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 c)] with y h e
      exact absurd e h
    · exact .of_forall fun y _ => lt_of_le_of_ne measureReal_nonneg (Ne.symm c)
  exact a.mono fun y h => h _ rfl
end Kol.Hd
