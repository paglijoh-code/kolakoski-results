import KolakoskiCore.DZDensSol
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# dekking-zero-one, §10: the conditional entropy `H_β(w₁ | [w])` of Theorem 14

* `pr β`: the conditional probability of `w₁ = 2` given the state `[w] = can w`.
* `Hc β`: the conditional entropy `H_β(w₁ | [w])`.
* `Hc_le`: Gibbs' inequality, `H_β(w₁ | [w]) ≤ -∫ log G dβ` if `G(w) + G(ρ w) ≤ 1`.
* `exists_guess`: continuous `G` come arbitrarily close.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

/-- The σ-algebra of the state. -/
abbrev mS : MeasurableSpace R := MeasurableSpace.comap can inferInstance

lemma mS_le : mS ≤ (inferInstance : MeasurableSpace R) := measurable_can.comap_le

/-- The indicator of `w₁ = 2`. -/
def I1 (w : R) : ℝ := if w 1 then 1 else 0

lemma continuous_sel {a b : R → ℝ} (ha : Continuous a) (hb : Continuous b) (n : ℕ) :
    Continuous fun w : R => if w n then a w else b w := by
  refine continuous_if (fun w hw => ?_) ha.continuousOn hb.continuousOn
  have : IsClopen {w : R | w n = true} :=
    (isClopen_discrete {true}).preimage (continuous_apply (A := fun _ : ℕ => Bool) n)
  rw [this.frontier_eq] at hw; exact hw.elim

lemma measurableSet_one (n : ℕ) : MeasurableSet {w : R | w n = true} :=
  ((isClopen_discrete {true}).preimage (continuous_apply (A := fun _ : ℕ => Bool) n)).isOpen.measurableSet

lemma measurable_sel {a b : R → ℝ} (ha : Measurable a) (hb : Measurable b) (n : ℕ) :
    Measurable fun w : R => if w n then a w else b w :=
  Measurable.ite (measurableSet_one n) ha hb

lemma measurable_I1 : Measurable I1 := measurable_sel measurable_const measurable_const 1

lemma I1_bd (w : R) : 0 ≤ I1 w ∧ I1 w ≤ 1 := by rw [I1]; split_ifs <;> simp

variable {β : Measure R} [IsProbabilityMeasure β]

lemma integrable_of_bd {f : R → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ w, |f w| ≤ C) :
    Integrable f β :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ h)

lemma integrable_I1 : Integrable I1 β :=
  integrable_of_bd measurable_I1 (C := 1) fun w => abs_le.2 ⟨by linarith [(I1_bd w).1], (I1_bd w).2⟩

/-- `P(w₁ = 2 | [w])`. -/
noncomputable def pr (β : Measure R) : R → ℝ := β[I1 | mS]

/-- The conditional entropy `H_β(w₁ | [w])`, in natural units. -/
noncomputable def Hc (β : Measure R) : ℝ := ∫ w, Real.binEntropy (pr β w) ∂β

omit [IsProbabilityMeasure β] in
lemma pr_sm : StronglyMeasurable[mS] (pr β) := stronglyMeasurable_condExp
omit [IsProbabilityMeasure β] in
lemma pr_meas : Measurable (pr β) := (pr_sm.mono mS_le).measurable
omit [IsProbabilityMeasure β] in
lemma pr_int : Integrable (pr β) β := integrable_condExp

lemma pr_bd : ∀ᵐ w ∂β, 0 ≤ pr β w ∧ pr β w ≤ 1 := by
  have h1 : 0 ≤ᵐ[β] pr β := condExp_nonneg (ae_of_all _ fun w => (I1_bd w).1)
  have h2 : pr β ≤ᵐ[β] β[fun _ => (1 : ℝ) | mS] :=
    condExp_mono integrable_I1 (integrable_const _) (ae_of_all _ fun w => (I1_bd w).2)
  rw [condExp_const mS_le] at h2
  filter_upwards [h1, h2] with w a b using ⟨a, b⟩

lemma sm_of_st {a : R → ℝ} (ha : Measurable a) (hs : IsSt a) : StronglyMeasurable[mS] a := by
  have : a = a ∘ can := funext fun w => (hs.can w).symm
  rw [this]
  exact (ha.comp (comap_measurable can)).stronglyMeasurable

/-- Averaging over the choice within a class. -/
lemma integral_sel {a b : R → ℝ} (ha : Measurable a) (hb : Measurable b) (hsa : IsSt a)
    (hsb : IsSt b) {C : ℝ} (hCa : ∀ w, |a w| ≤ C) (hCb : ∀ w, |b w| ≤ C) :
    ∫ w, (if w 1 then a w else b w) ∂β = ∫ w, (pr β w * a w + (1 - pr β w) * b w) ∂β := by
  have hab : Measurable (a - b) := ha.sub hb
  have hs : StronglyMeasurable[mS] (a - b) := (sm_of_st ha hsa).sub (sm_of_st hb hsb)
  have hI : Integrable ((a - b) * I1) β :=
    integrable_of_bd (hab.mul measurable_I1) (C := C + C) fun w => by
      rw [Pi.mul_apply, abs_mul]
      have h1 : |(a - b) w| ≤ C + C := (abs_sub _ _).trans (add_le_add (hCa w) (hCb w))
      have h2 : |I1 w| ≤ 1 := abs_le.2 ⟨by linarith [(I1_bd w).1], (I1_bd w).2⟩
      calc _ ≤ (C + C) * 1 := mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
        _ = _ := mul_one _
  have h1 : β[(a - b) * I1 | mS] =ᵐ[β] (a - b) * pr β :=
    condExp_mul_of_stronglyMeasurable_left hs hI integrable_I1
  have h2 : ∫ w, ((a - b) * I1) w ∂β = ∫ w, ((a - b) * pr β) w ∂β := by
    rw [← integral_condExp mS_le, integral_congr_ae h1]
  have hbI : Integrable b β := integrable_of_bd hb hCb
  have hI2 : Integrable ((a - b) * pr β) β := integrable_condExp.congr h1
  calc _ = ∫ w, (((a - b) * I1) w + b w) ∂β := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [Pi.mul_apply, Pi.sub_apply, I1]; split_ifs <;> ring
    _ = ∫ w, (((a - b) * pr β) w + b w) ∂β := by
        rw [integral_add hI hbI, integral_add hI2 hbI, h2]
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [Pi.mul_apply, Pi.sub_apply]; ring

/-- The pointwise Gibbs inequality. -/
lemma binEntropy_le {p a b : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 1) :
    Real.binEntropy p ≤ p * (-Real.log a) + (1 - p) * (-Real.log b) := by
  have key : ∀ {q c : ℝ}, 0 ≤ q → 0 < c → q * Real.log q⁻¹ ≤ q * (-Real.log c) + c - q := by
    intro q c hq hc
    rcases hq.eq_or_lt with rfl | hq
    · simp [hc.le]
    · have h := Real.log_le_sub_one_of_pos (div_pos hc hq)
      rw [Real.log_div hc.ne' hq.ne'] at h
      have h2 := mul_le_mul_of_nonneg_left h hq.le
      have h3 : q * (c / q - 1) = c - q := by field_simp
      rw [Real.log_inv]; nlinarith
  rw [Real.binEntropy]
  linarith [key h0 ha, key (sub_nonneg.2 h1) hb]

lemma abs_log_le {η x : ℝ} (hη : 0 < η) (h : η ≤ x) (h1 : x ≤ 1) :
    |-Real.log x| ≤ -Real.log η := by
  have h2 := Real.log_le_log hη h
  have h3 := Real.log_nonpos (hη.le.trans h) h1
  rw [abs_of_nonneg (by linarith)]; linarith

lemma ci_st (i : Bool) (w : R) : ci i (rho w) = ci i w := by
  rw [← ci_can, can_rho, ci_can]

lemma ci_add (G : R → ℝ) (w : R) : G (ci true w) + G (ci false w) = G w + G (rho w) := by
  rcases can_eq_or w with h | h
  · simp [ci, h]; ring
  · simp [ci, h]

lemma binEntropy_int : Integrable (fun w => Real.binEntropy (pr β w)) β := by
  refine Integrable.of_bound
    (Real.binEntropy_continuous.measurable.comp pr_meas).aestronglyMeasurable (Real.log 2) ?_
  filter_upwards [pr_bd (β := β)] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.binEntropy_nonneg hw.1 hw.2)]
  exact Real.binEntropy_le_log_two

/-- **Gibbs' inequality**: `H_β(w₁ | [w]) ≤ -∫ log G dβ`. -/
theorem Hc_le {G : R → ℝ} (hG : Measurable G) {η : ℝ} (hη : 0 < η) (h : ∀ w, η ≤ G w)
    (hs : ∀ w, G w + G (rho w) ≤ 1) : Hc β ≤ ∫ w, -Real.log (G w) ∂β := by
  have h1 : ∀ w, G w ≤ 1 := fun w => by linarith [hs w, h (rho w)]
  have hm : ∀ i, Measurable fun w => -Real.log (G (ci i w)) := fun i =>
    (Real.measurable_log.comp (hG.comp (measurable_ci i))).neg
  have hst : ∀ i, IsSt fun w => -Real.log (G (ci i w)) := fun i w => by simp only [ci_st]
  have hb : ∀ i w, |-Real.log (G (ci i w))| ≤ -Real.log η := fun i w => abs_log_le hη (h _) (h1 _)
  have e : ∫ w, -Real.log (G w) ∂β
      = ∫ w, (if w 1 then -Real.log (G (ci true w)) else -Real.log (G (ci false w))) ∂β := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have := ci_self w
    cases hw : w 1 <;> rw [hw] at this
    · simp only [hw, Bool.false_eq_true, ite_false, this]
    · simp only [hw, ite_true, this]
  rw [e, integral_sel (hm true) (hm false) (hst true) (hst false) (hb true) (hb false)]
  have hint : ∀ {f : R → ℝ} (i : Bool), Integrable f β →
      Integrable (fun w => f w * -Real.log (G (ci i w))) β := fun i hf =>
    hf.mul_bdd (c := -Real.log η) (hm i).aestronglyMeasurable (ae_of_all _ fun w => hb i w)
  refine integral_mono_ae binEntropy_int
    ((hint true pr_int).add (hint false ((integrable_const 1).sub pr_int))) ?_
  filter_upwards [pr_bd (β := β)] with w hw
  exact binEntropy_le hw.1 hw.2 (hη.trans_le (h _)) (hη.trans_le (h _)) (by rw [ci_add]; exact hs w)

/-- Continuous guesses come arbitrarily close to the conditional entropy. -/
theorem exists_guess {ε : ℝ} (hε : 0 < ε) : ∃ G : R → ℝ, ∃ η > 0, Continuous G ∧ (∀ w, η ≤ G w) ∧
    (∀ w, G w + G (rho w) ≤ 1) ∧ ∫ w, -Real.log (G w) ∂β ≤ Hc β + ε := by
  -- the clipping parameter
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ -Real.log (1 - 2 * η) ≤ ε / 2 := by
    have hc : ContinuousAt (fun η : ℝ => -Real.log (1 - 2 * η)) 0 :=
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).log (by change (1 - 2 * (0:ℝ)) ≠ 0; rw [mul_zero, sub_zero]; exact one_ne_zero)).neg
    have h1 : ∀ᶠ η : ℝ in 𝓝 0, -Real.log (1 - 2 * η) < ε / 2 :=
      hc.eventually_lt_const (by simpa using hε)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (δ / 2) (1 / 4), by positivity, (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    refine (h ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  -- the conditional probability as a function of the state
  obtain ⟨P, hP, hPe⟩ : ∃ P : R → ℝ, Measurable P ∧ pr β = P ∘ can :=
    (pr_sm (β := β)).measurable.exists_eq_measurable_comp
  have hprob : IsProbabilityMeasure (β.map can) :=
    (Measure.isProbabilityMeasure_map_iff measurable_can.aemeasurable).2 inferInstance
  have hPi : Integrable P (β.map can) :=
    (integrable_map_measure hP.aestronglyMeasurable measurable_can.aemeasurable).2
      (hPe ▸ pr_int)
  obtain ⟨g, hg, -⟩ := hPi.exists_boundedContinuous_integral_sub_le (ε := η * ε / 2) (by positivity)
  -- clip
  let q : R → ℝ := fun w => max 0 (min 1 (g (can w)))
  have hqc : Continuous q := continuous_const.max (continuous_const.min (g.continuous.comp continuous_can))
  have hq0 : ∀ w, 0 ≤ q w := fun w => le_max_left _ _
  have hq1 : ∀ w, q w ≤ 1 := fun w => max_le zero_le_one (min_le_left _ _)
  have hqs : IsSt q := fun w => by simp only [q, can_rho]
  let a : R → ℝ := fun w => η + (1 - 2 * η) * q w
  let b : R → ℝ := fun w => η + (1 - 2 * η) * (1 - q w)
  have hc : 0 < 1 - 2 * η := by linarith
  have ha : ∀ w, η ≤ a w := fun w => le_add_of_nonneg_right (mul_nonneg hc.le (hq0 w))
  have hb : ∀ w, η ≤ b w := fun w =>
    le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.2 (hq1 w)))
  have hab : ∀ w, a w + b w = 1 := fun w => by simp only [a, b]; ring
  have hac : Continuous a := continuous_const.add (continuous_const.mul hqc)
  have hbc : Continuous b := continuous_const.add (continuous_const.mul (continuous_const.sub hqc))
  have has : IsSt a := fun w => by simp only [a, hqs w]
  have hbs : IsSt b := fun w => by simp only [b, hqs w]
  refine ⟨fun w => if w 1 then a w else b w, η, hη0, continuous_sel hac hbc 1,
    fun w => ?_, fun w => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [ha w, hb w]
  · dsimp only; rw [rho_one, has w, hbs w]
    cases w 1 <;> simp <;> linarith [hab w]
  · have a1 : ∀ w, a w ≤ 1 := fun w => by linarith [hab w, hb w]
    have b1 : ∀ w, b w ≤ 1 := fun w => by linarith [hab w, ha w]
    have hla : Measurable fun w => -Real.log (a w) := (Real.measurable_log.comp hac.measurable).neg
    have hlb : Measurable fun w => -Real.log (b w) := (Real.measurable_log.comp hbc.measurable).neg
    have ba : ∀ w, |-Real.log (a w)| ≤ -Real.log η := fun w => abs_log_le hη0 (ha w) (a1 w)
    have bb : ∀ w, |-Real.log (b w)| ≤ -Real.log η := fun w => abs_log_le hη0 (hb w) (b1 w)
    have e : ∫ w, -Real.log (if w 1 then a w else b w) ∂β
        = ∫ w, (if w 1 then -Real.log (a w) else -Real.log (b w)) ∂β :=
      integral_congr_ae (ae_of_all _ fun w => by dsimp only; split_ifs <;> rfl)
    rw [e, integral_sel hla hlb (fun w => by simp only [has w]) (fun w => by simp only [hbs w]) ba bb]
    -- the pointwise estimate
    have dif : Integrable (fun w => |pr β w - q w|) β :=
      (pr_int.sub (integrable_of_bd hqc.measurable (C := 1) fun w =>
        abs_le.2 ⟨by linarith [hq0 w], hq1 w⟩)).abs
    have hD : ∫ w, |pr β w - q w| ∂β ≤ η * ε / 2 := by
      have h1 : ∫ w, |pr β w - q w| ∂β ≤ ∫ w, |P (can w) - g (can w)| ∂β := by
        refine integral_mono_ae dif ?_ ?_
        · have := (integrable_map_measure (hP.sub g.continuous.measurable).aestronglyMeasurable
            measurable_can.aemeasurable).1 (hPi.sub (g.integrable (β.map can)))
          exact this.abs
        · filter_upwards [pr_bd (β := β)] with w hw
          have e2 : pr β w = P (can w) := congrFun hPe w
          rw [e2] at hw ⊢
          simp only [q]
          generalize P (can w) = x at *
          generalize g (can w) = y at *
          rcases le_total y 0 with h | h
          · rw [min_eq_right (by linarith), max_eq_left h, sub_zero, abs_of_nonneg hw.1,
              abs_of_nonneg (by linarith [hw.1])]; linarith
          · rcases le_total y 1 with h' | h'
            · rw [min_eq_right h', max_eq_right h]
            · rw [min_eq_left h', max_eq_right zero_le_one, abs_of_nonpos (by linarith [hw.2]),
                abs_of_nonpos (by linarith [hw.2])]; linarith
      refine h1.trans ?_
      have h2 := integral_map (μ := β) measurable_can.aemeasurable
        (f := fun x => |P x - g x|) (hP.sub g.continuous.measurable).abs.aestronglyMeasurable
      rw [← h2]; simpa only [Real.norm_eq_abs] using hg
    have hint : ∀ {f φ : R → ℝ}, Measurable φ → (∀ w, |φ w| ≤ -Real.log η) → Integrable f β →
        Integrable (fun w => f w * φ w) β := fun hφ hb' hf =>
      hf.mul_bdd (c := -Real.log η) hφ.aestronglyMeasurable (ae_of_all _ fun w => hb' w)
    have key : ∀ᵐ w ∂β, pr β w * -Real.log (a w) + (1 - pr β w) * -Real.log (b w)
        ≤ Real.binEntropy (pr β w) + ε / 2 + η⁻¹ * |pr β w - q w| := by
      filter_upwards [pr_bd (β := β)] with w hw
      have hx0 := hw.1; have hx1 := hw.2
      have hA := ha w; have hB := hb w
      have eA : a w = η + (1 - 2 * η) * q w := rfl
      have eB : b w = η + (1 - 2 * η) * (1 - q w) := rfl
      generalize pr β w = x at *
      have hD0 := abs_nonneg (x - q w)
      -- one side
      have side : ∀ {y z A : ℝ}, 0 ≤ y → η ≤ A → A = η + (1 - 2 * η) * z → |y - z| = |x - q w| →
          y * -Real.log A ≤ y * Real.log y⁻¹ + y * (ε / 2) + y * (η⁻¹ * |x - q w|) := by
        intro y z A hy hAη hAe hyz
        rcases hy.eq_or_lt with rfl | hy
        · simp
        have hA0 : 0 < A := hη0.trans_le hAη
        have h1 : (1 - 2 * η) * y ≤ A * (1 + η⁻¹ * |x - q w|) := by
          have h2 : y ≤ z + |x - q w| := by rw [← hyz]; linarith [le_abs_self (y - z)]
          have h3 : |x - q w| ≤ A * (η⁻¹ * |x - q w|) := by
            rw [← mul_assoc]
            refine le_mul_of_one_le_left hD0 ?_
            rw [← div_eq_mul_inv, le_div_iff₀ hη0]; linarith
          have h4 := mul_le_mul_of_nonneg_left h2 hc.le
          have h5 : (1 - 2 * η) * |x - q w| ≤ |x - q w| :=
            mul_le_of_le_one_left hD0 (by linarith)
          nlinarith
        have hpos : 0 < 1 + η⁻¹ * |x - q w| := by positivity
        have h2 := Real.log_le_log (mul_pos hc hy) h1
        rw [Real.log_mul hc.ne' hy.ne', Real.log_mul hA0.ne' hpos.ne'] at h2
        have h3 := Real.log_le_sub_one_of_pos hpos
        rw [← mul_add, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hy.le
        rw [Real.log_inv]; linarith
      have s1 := side hx0 hA eA rfl
      have s2 := side (sub_nonneg.2 hx1) hB eB (by rw [abs_sub_comm]; congr 1; ring)
      rw [Real.binEntropy]
      linarith
    have hI0 : Integrable (fun w => Real.binEntropy (pr β w) + ε / 2 + η⁻¹ * |pr β w - q w|) β :=
      (binEntropy_int.add (integrable_const _)).add (dif.const_mul _)
    refine (integral_mono_ae ((hint hla ba pr_int).add
      (hint hlb bb ((integrable_const 1).sub pr_int))) hI0 key).trans ?_
    rw [integral_add (f := fun w => Real.binEntropy (pr β w) + ε / 2)
      (binEntropy_int.add (integrable_const _)) (dif.const_mul _),
      integral_add binEntropy_int (integrable_const _), integral_const, integral_const_mul]
    have h5 : η⁻¹ * ∫ w, |pr β w - q w| ∂β ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left hD (inv_nonneg.2 hη0.le)
      refine this.trans (le_of_eq ?_); field_simp
    simp only [probReal_univ, one_smul]
    have : Hc β = ∫ w, Real.binEntropy (pr β w) ∂β := rfl
    linarith

end Ray
end DZ
end Kol
