import HdRat
import KcCor

/-!
# measures/history-density, Theorem 4 (b): the visits of a history class to a word

For almost every history z with d(z) > 0 and each n, the share of the places j ≥ 0 of the history class of site 0
at which x₀…x_{n−1} begins converges to a number q_n > 0 (`class_visits`), and b_n/q_n has a finite limit as n → ∞,
where b_n is the frequency of x₀…x_{n−1} in the row.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open FL hiding Gd
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal
variable {x y : ℤ → Bool}

lemma ae_np {p : (ℤ → Bool) → Prop} : (∀ᵐ x ∂np, p x) ↔ ∀ᵐ x ∂nu, p x := by
  constructor <;> intro h
  · obtain ⟨V,hV,mV,nV⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    exact ae_iff.2 (measure_mono_null hV ((np_null mV).1 nV))
  · obtain ⟨V,hV,mV,nV⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    exact ae_iff.2 (measure_mono_null hV ((np_null mV).2 nV))

lemma row_np {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ z ∂(Q.map pt), p z.1 := by
  have e : (Q.map pt).map Prod.fst = np := by
    rw [Measure.map_map measurable_fst Uq.measurable_pt]; exact Q_fst
  have h := ae_np.2 h
  rw [← e] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

lemma kp_moves : ∀ᵐ x ∂nu, ∀ k : ℕ, Kp (zsh k x) = Kp x := by
  filter_upwards [FG.ae_all_zsh nu_mem Kc.kp_shift] with x h k
  induction k with
  | zero => exact congrArg Kp (funext fun i => congrArg x (add_zero i))
  | succ k ih =>
    rw [← ih,← h k,zsh_zsh]
    congr 2; push_cast; ring

/-- The event that the row begins with the word v. -/
def Bw {n : ℕ} (v : Fin n → Bool) : Set (ℤ → Bool) := fw n ⁻¹' {v}
lemma meas_Bw {n : ℕ} (v : Fin n → Bool) : MeasurableSet (Bw v) := measurable_fw n (measurableSet_singleton v)

/-- Facts about a law for which a map is ergodic, for almost every point. -/
lemma class_visits {e : ℝ≥0∞} (e0 : e ≠ 0) :
    ∀ᵐ z ∂(Q.map pt).restrict (Ev 1 e), ∃ q : ℕ → ℝ, (∀ n, 0 < q n) ∧
      (∀ n, Tendsto (fun I : ℕ => birkhoffAverage ℝ (Sf 1)
        (fun y : Z => (Bw (fw n z.1)).indicator (fun _ => (1:ℝ)) y.1) I z) atTop (𝓝 (q n))) ∧
      ∃ L, Tendsto (fun n => (Kp z.1).real (Bw (fw n z.1))/q n) atTop (𝓝 L) := by
  let ρ' := (Q.map pt).restrict (Ev 1 e)
  have mp : MeasurePreserving (Sf 1) ρ' ρ' := Sf_mp lw_Q 1 e0
  let K := Kz (Sf 1) ρ'
  let g (n : ℕ) (v : Fin n → Bool) (y : Z) : ℝ := (Bw v).indicator (fun _ => (1:ℝ)) y.1
  let F (n : ℕ) (v : Fin n → Bool) (y : Z) : ℝ := (Kp y.1).real (Bw v)
  have mg (n v) : Measurable (g n v) := (measurable_const.indicator (meas_Bw v)).comp measurable_fst
  have mF (n v) : Measurable (F n v) := (meas_kp _ (meas_Bw v)).comp measurable_fst
  have ig (n v) : Integrable (g n v) ρ' := .of_bound (mg n v).aestronglyMeasurable 1 (.of_forall fun y => by
    by_cases c : y.1 ∈ Bw v
    · simp only [g,indicator_of_mem c,norm_one,le_refl]
    · simp only [g,indicator_of_notMem c,norm_zero,zero_le_one])
  have iF (n v) : Integrable (F n v) ρ' := .of_bound (mF n v).aestronglyMeasurable 1 (.of_forall fun y => by
    have : IsProbabilityMeasure (Kp y.1) := inferInstanceAs (IsProbabilityMeasure (cK nu y.1))
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have a1 : ∀ᵐ z ∂ρ', ∀ n v, Tendsto (fun I => birkhoffAverage ℝ (Sf 1) (g n v) I z) atTop (𝓝 (∫ y, g n v y ∂K z)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun v => birk mp (mg n v) (ig n v)
  have a2 : ∀ᵐ z ∂ρ', ∀ n v, Tendsto (fun I => birkhoffAverage ℝ (Sf 1) (F n v) I z) atTop (𝓝 (∫ y, F n v y ∂K z)) :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun v => birk mp (mF n v) (iF n v)
  have inv : ∀ᵐ z ∂ρ', ∀ n v, F n v (Sf 1 z) = F n v z := by
    filter_upwards [ae_restrict_of_ae (row_np kp_moves)] with z h n v
    show (Kp (zsh (1*Gn 1 z) z.1)).real _ = _
    rw [one_mul,h]
  have a3 : ∀ᵐ z ∂ρ', ∀ n v, F n v z = ∫ y, F n v y ∂K z := by
    filter_upwards [a2,orbit mp inv] with z h i n v
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (h n v)
    filter_upwards [eventually_gt_atTop 0] with I hI
    have e (k : ℕ) : F n v ((Sf 1)^[k] z) = F n v z := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',i k n v,ih]
    have : (I:ℝ) ≠ 0 := by positivity
    rw [Dk.birk_eq,Finset.sum_congr rfl fun k _ => e k,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  let q (n : ℕ) (z : Z) : ℝ := (K z).real (Prod.fst ⁻¹' Bw (fw n z.1))
  have mq (n) : Measurable (q n) := by
    have : Measurable fun p : Z × (Fin n → Bool) => (K p.1).real (Prod.fst ⁻¹' Bw p.2) :=
      measurable_from_prod_countable_left fun v =>
        ((K.measurable_coe (measurable_fst (meas_Bw v))).ennreal_toReal : Measurable fun z => (K z).real _)
    exact this.comp (measurable_id.prodMk ((measurable_fw n).comp measurable_fst))
  have mb (n) : Measurable fun z : Z => (Kp z.1).real (Bw (fw n z.1)) := by
    have : Measurable fun p : Z × (Fin n → Bool) => F n p.2 p.1 := measurable_from_prod_countable_left fun v => mF n v
    exact this.comp (measurable_id.prodMk ((measurable_fw n).comp measurable_fst))
  have key : ∀ᵐ z ∂ρ', (∀ n, 0 < q n z) ∧ ∃ L, Tendsto (fun n => (Kp z.1).real (Bw (fw n z.1))/q n z) atTop (𝓝 L) := by
    have ms : MeasurableSet {z : Z | (∀ n, 0 < q n z) ∧
        ∃ L, Tendsto (fun n => (Kp z.1).real (Bw (fw n z.1))/q n z) atTop (𝓝 L)} := by
      have m1 : MeasurableSet {z : Z | ∀ n, 0 < q n z} := by
        have : {z : Z | ∀ n, 0 < q n z} = ⋂ n, {z | 0 < q n z} := by ext; simp
        rw [this]; exact .iInter fun n => measurableSet_lt measurable_const (mq n)
      exact m1.inter (measurableSet_exists_tendsto fun n => (mb n).div (mq n))
    refine of_comp (f := Sf 1) ms ?_
    have t : ∀ᵐ ω ∂ρ', ∀ᵐ z ∂K ω, ∀ n v, F n v z = ∫ y, F n v y ∂K z := by
      have := a3
      rw [← Kz_bind (f := Sf 1) (μ := ρ')] at this
      exact Measure.ae_ae_of_ae_bind K.measurable.aemeasurable this
    filter_upwards [t,Kz_eq mp] with ω t c
    obtain ⟨z0,h0,c0⟩ := (t.and c).exists
    let P : Measure (ℤ → Bool) := (K ω).map Prod.fst
    have pP : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
    have pη : IsProbabilityMeasure (Kp z0.1) := inferInstanceAs (IsProbabilityMeasure (cK nu z0.1))
    filter_upwards [t,c,ae_of_ae_map measurable_fst.aemeasurable (wm_pos (P := P)),
      ae_of_ae_map measurable_fst.aemeasurable (ratio_lim (P := P) (η := Kp z0.1))] with z h1 h2 h3 h4
    have eq (n) : wm P n z.1 = q n z := by
      show P.real _ = (K z).real _
      rw [show K z = K ω from h2]
      exact map_measureReal_apply measurable_fst (meas_Bw (fw n z.1))
    have ek (n) : wm (Kp z0.1) n z.1 = (Kp z.1).real (Bw (fw n z.1)) := by
      show F n _ z0 = F n _ z
      rw [h0,h1,show K z = K ω from h2,show K z0 = K ω from c0]
    simp only [eq,ek] at h3 h4
    exact ⟨h3,h4⟩
  filter_upwards [a1,key] with z h k
  refine ⟨fun n => q n z,k.1,fun n => ?_,k.2⟩
  have := h n (fw n z.1)
  have e : ∫ y, g n (fw n z.1) y ∂K z = q n z := by
    have e : g n (fw n z.1) = (Prod.fst ⁻¹' Bw (fw n z.1) : Set Z).indicator fun _ => (1:ℝ) := rfl
    rw [e,integral_indicator_const _ (measurable_fst (meas_Bw _)),smul_eq_mul,mul_one]
  rw [e] at this
  exact this
end Kol.Hd
