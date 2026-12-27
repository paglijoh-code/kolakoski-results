import KolakoskiCore.DZSect

/-!
# dekking-zero-one §10.10: a bounded density with respect to the fair measure gives (10.8)

The table of Theorem 12(c) is replaced by `R = ∑ s^{-n} L_n` for `s > 3/2`, which is integrable
for the fair measure since `E L_n = 2 (3/2)^{n-1}`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology
open scoped ENNReal

/-- `∑ L_n / sⁿ`. -/
noncomputable def RE (s : ℝ) (w : R) : ℝ≥0∞ := ∑' n, ENNReal.ofReal ((LL n w : ℝ) / s ^ n)

/-- The part of one member. -/
noncomputable def RS (s : ℝ) (w : R) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal ((SS (n + 1) w : ℝ) / s ^ (n + 1))

lemma measurable_RE (s : ℝ) : Measurable (RE s) :=
  Measurable.tsum fun n => ENNReal.measurable_ofReal.comp
    ((show DepN n fun w : R => (LL n w : ℝ) / s ^ n from fun v w h => by
      simp only [LL_congr h]).measurable.mono (Fil.le n) le_rfl)

lemma RE_rho (s : ℝ) (w : R) : RE s (rho w) = RE s w := by simp only [RE, LL_rho]

lemma RE_eq {s : ℝ} (hs : 0 < s) (w : R) : RE s w = 1 + (RS s w + RS s (rho w)) := by
  rw [RE, tsum_eq_zero_add' CompleteLattice.summable]
  congr 1
  · simp [LL_zero]
  · rw [RS, RS, ← tsum_add]
    refine tsum_congr fun n => ?_
    rw [LL_succ, Nat.cast_add, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]

lemma RE_nx {s : ℝ} (hs : 0 < s) {j : ℕ} {w : R} (h : Beg j w) :
    RE s (nx w) * ENNReal.ofReal (1 / s ^ (j + 1)) ≤ RS s w := by
  rw [RE, ← ENNReal.tsum_mul_right]
  have : ∀ n, ENNReal.ofReal ((LL n (nx w) : ℝ) / s ^ n) * ENNReal.ofReal (1 / s ^ (j + 1))
      = ENNReal.ofReal ((SS (n + j + 1) w : ℝ) / s ^ (n + j + 1)) := fun n => by
    rw [← ENNReal.ofReal_mul (by positivity), SS_beg h (by omega), nx_beg h,
      show n + j + 1 - (j + 1) = n by omega, div_mul_div_comm, mul_one, ← pow_add]; rfl
  simp only [this]
  exact tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + j)
    (fun a b hab => by simpa using hab)
    (fun n => ENNReal.ofReal ((SS (n + 1) w : ℝ) / s ^ (n + 1)))

lemma lintegral_LL (n : ℕ) : ∫⁻ v, ENNReal.ofReal (lr n v) ∂fm = 1 := by
  have := nm_Fil (n := n) (S := univ) MeasurableSet.univ
  rwa [Measure.restrict_univ, measure_univ] at this

lemma lintegral_RE {s : ℝ} (hs : 3 / 2 < s) : ∫⁻ v, RE s v ∂fm ≠ ∞ := by
  have hs0 : 0 < s := by linarith
  have hm : ∀ n, Measurable fun w : R => ENNReal.ofReal ((LL n w : ℝ) / s ^ n) := fun n =>
    ENNReal.measurable_ofReal.comp
      ((show DepN n fun w : R => (LL n w : ℝ) / s ^ n from fun v w h => by
        simp only [LL_congr h]).measurable.mono (Fil.le n) le_rfl)
  simp only [RE]
  rw [lintegral_tsum fun n => (hm n).aemeasurable, tsum_eq_zero_add' CompleteLattice.summable]
  refine ENNReal.add_ne_top.2 ⟨by simp [LL_zero], ?_⟩
  have e : ∀ n, ∫⁻ w, ENNReal.ofReal ((LL (n + 1) w : ℝ) / s ^ (n + 1)) ∂fm
      = ENNReal.ofReal (2 / s * (3 / 2 / s) ^ n) := fun n => by
    have h1 : ∀ w, ENNReal.ofReal ((LL (n + 1) w : ℝ) / s ^ (n + 1))
        = ENNReal.ofReal (2 / s * (3 / 2 / s) ^ n) * ENNReal.ofReal (lr n w) := fun w => by
      rw [← ENNReal.ofReal_mul (by positivity), lr]
      congr 1; rw [div_pow]; field_simp; ring
    simp only [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_LL, mul_one]
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).2 hs)).mul_left _)]
  exact ENNReal.ofReal_ne_top

/-- An admissible law with a bounded density satisfies (10.8). -/
theorem JSineq_of_le {β : Measure R} (hβ : Adm β) {C : ℝ≥0∞} (hC : C ≠ ∞) (h : β ≤ C • fm) :
    JSineq β := by
  have := hβ.prob
  have hE := hβ.one_le
  rw [JSineq_iff hβ]
  suffices H : ∀ t, (3:ℝ) / 2 < t → Hc β ≤ Real.log t * Ek β by
    have h1 : Tendsto (fun t => Real.log t * Ek β) (𝓝[>] (3 / 2)) (𝓝 (Real.log (3 / 2) * Ek β)) :=
      (((Real.continuousAt_log (by norm_num)).tendsto).mul_const _).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall H)
  intro t ht
  obtain ⟨s, hs1, hs2⟩ := exists_between ht
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  set η : ℝ := (1 - s / t) / 2 with hη
  have hst : s / t < 1 := (div_lt_one ht0).2 hs2
  have hst0 : 0 < s / t := by positivity
  have hη0 : 0 < η := by linarith
  have hη2 : η ≤ 1 / 2 := by linarith
  -- the potential
  have hfin : ∫⁻ v, RE s v ∂β ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono' h le_rfl)
    rw [lintegral_smul_measure]
    exact ENNReal.mul_ne_top hC (lintegral_RE hs1)
  have hgood : ∀ᵐ w ∂β, RE s w ≠ ∞ := by
    filter_upwards [ae_lt_top (measurable_RE s) hfin] with w hw using hw.ne
  let F : R → ℝ := fun w => (RE s w).toReal
  have hFm : Measurable F := (measurable_RE s).ennreal_toReal
  have hFst : ∀ w, F (rho w) = F w := fun w => by simp only [F, RE_rho]
  have hF1 : ∀ w, RE s w ≠ ∞ → 1 ≤ F w := fun w hw => by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hw (by rw [RE_eq hs0]; exact le_self_add)
  have hFi : Integrable F β := integrable_toReal_of_lintegral_ne_top
    (measurable_RE s).aemeasurable hfin
  have hTle : ∀ w, RE s w ≠ ∞ → Tm s F w ≤ (RS s w).toReal := fun w hw => by
    have h1 : RS s w ≠ ∞ := by
      rw [RE_eq hs0] at hw
      exact (ENNReal.add_ne_top.1 (ENNReal.add_ne_top.1 hw).2).1
    rcases beg_cases w with ⟨j, hj⟩ | h0
    · have := ENNReal.toReal_mono h1 (RE_nx hs0 hj)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
      rw [Tm_beg hj, ← nx_beg hj]; simpa [F, div_eq_mul_inv] using this
    · rw [Tm_none h0]; exact ENNReal.toReal_nonneg
  have hA : ∀ w, RE s w ≠ ∞ → Tm s F w + Tm s F (rho w) ≤ F w := fun w hw => by
    have h1 := hTle w hw
    have h2 := hTle (rho w) (by rwa [RE_rho])
    have hw' := hw
    rw [RE_eq hs0] at hw'
    obtain ⟨-, h3⟩ := ENNReal.add_ne_top.1 hw'
    obtain ⟨h4, h5⟩ := ENNReal.add_ne_top.1 h3
    have : F w = 1 + ((RS s w).toReal + (RS s (rho w)).toReal) := by
      simp only [F]; rw [RE_eq hs0, ENNReal.toReal_add ENNReal.one_ne_top h3,
        ENNReal.toReal_add h4 h5, ENNReal.toReal_one]
    linarith
  have hnx : ∀ w j, Beg j w → RE s w ≠ ∞ → RE s (nx w) ≠ ∞ := fun w j hj hw h0 => by
    have h1 : RS s w ≠ ∞ := by
      rw [RE_eq hs0] at hw
      exact (ENNReal.add_ne_top.1 (ENNReal.add_ne_top.1 hw).2).1
    refine h1 (top_le_iff.1 (le_trans (le_of_eq ?_) (RE_nx hs0 hj)))
    rw [h0, ENNReal.top_mul]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hF0 : ∀ w, 0 ≤ F w := fun w => ENNReal.toReal_nonneg
  have hT : ∀ w, Tm t F w ≤ s / t * Tm s F w := fun w => by
    rcases beg_cases w with ⟨j, h⟩ | h
    · rw [Tm_beg h, Tm_beg h]
      have h1 : (s / t) ^ (j + 1) ≤ s / t :=
        pow_le_of_le_one (by positivity) hst.le (by omega)
      have h2 : F (tl^[j + 1] w) / t ^ (j + 1)
          = (s / t) ^ (j + 1) * (F (tl^[j + 1] w) / s ^ (j + 1)) := by
        rw [div_pow]; field_simp
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (div_nonneg (hF0 _) (by positivity))
    · rw [Tm_none h, Tm_none h, mul_zero]
  have hTn : ∀ w, 0 ≤ Tm t F w := Tm_nonneg ht0.le hF0
  classical
  let G : R → ℝ := fun w => if RE s w = ∞ then 1 / 2 else Tm t F w / F w + η
  have hG : Measurable G := Measurable.ite (measurable_RE s (measurableSet_singleton _))
    measurable_const (((measurable_Tm hFm).div hFm).add_const _)
  have hGη : ∀ w, η ≤ G w := fun w => by
    simp only [G]; split_ifs
    · exact hη2
    · exact le_add_of_nonneg_left (div_nonneg (hTn w) (hF0 w))
  have hGs : ∀ w, G w + G (rho w) ≤ 1 := fun w => by
    simp only [G, RE_rho]
    split_ifs with hw
    · norm_num
    · have hp : 0 < F w := one_pos.trans_le (hF1 w hw)
      rw [hFst w]
      have h1 : Tm t F w + Tm t F (rho w) ≤ s / t * F w := by
        have h2 := mul_le_mul_of_nonneg_left (hA w hw) hst0.le
        linarith [hT w, hT (rho w)]
      have h3 : Tm t F w / F w + Tm t F (rho w) / F w ≤ s / t := by
        rw [← add_div, div_le_iff₀ hp]; exact h1
      linarith
  refine (Hc_le hG hη0 hGη hGs).trans ?_
  -- the logarithm of the potential
  have hlm : Measurable fun w => Real.log (F w) := Real.measurable_log.comp hFm
  have i1 : Integrable (fun w => Real.log (F w)) β := by
    refine Integrable.mono' hFi hlm.aestronglyMeasurable ?_
    filter_upwards [hgood] with w hw
    have := hF1 w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg this)]
    linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le this)]
  have hcan : ∀ w, F (can w) = F w := (show IsSt F from hFst).can
  have i2 : Integrable (fun w => Real.log (F (nx w))) β := by
    have h1 : Integrable (fun x => Real.log (F x)) (β.map can) := by
      rw [integrable_map_measure hlm.aestronglyMeasurable measurable_can.aemeasurable]
      exact i1.congr (ae_of_all _ fun w => by simp only [Function.comp, hcan])
    rw [hβ.stat, integrable_map_measure hlm.aestronglyMeasurable
      (measurable_can.comp measurable_nx).aemeasurable] at h1
    exact h1.congr (ae_of_all _ fun w => by simp only [Function.comp, hcan])
  have e : ∫ w, Real.log (F (nx w)) ∂β = ∫ w, Real.log (F w) ∂β := by
    calc _ = ∫ w, (fun x => Real.log (F x)) ((can ∘ nx) w) ∂β :=
          integral_congr_ae (ae_of_all _ fun w => by simp only [Function.comp, hcan])
      _ = ∫ x, Real.log (F x) ∂(β.map (can ∘ nx)) :=
          (integral_map (measurable_can.comp measurable_nx).aemeasurable
            hlm.aestronglyMeasurable).symm
      _ = ∫ x, Real.log (F x) ∂(β.map can) := by rw [hβ.stat]
      _ = ∫ w, (fun x => Real.log (F x)) (can w) ∂β :=
          integral_map measurable_can.aemeasurable hlm.aestronglyMeasurable
      _ = _ := integral_congr_ae (ae_of_all _ fun w => by simp only [hcan])
  have hle : ∫ w, -Real.log (G w) ∂β
      ≤ ∫ w, (Real.log t * kk w + (Real.log (F w) - Real.log (F (nx w)))) ∂β := by
    refine integral_mono_ae (integrable_of_bd (Real.measurable_log.comp hG).neg fun w =>
      abs_log_le hη0 (hGη w) (by linarith [hGs w, hGη (rho w)]))
      ((hβ.int.const_mul _).add (i1.sub i2)) ?_
    filter_upwards [hβ.fin, hgood] with w ⟨j, hj⟩ hw
    have p1 : 0 < F w := one_pos.trans_le (hF1 w hw)
    have p2 : 0 < F (tl^[j + 1] w) := by
      rw [← nx_beg hj]; exact one_pos.trans_le (hF1 _ (hnx w j hj hw))
    have eG : G w = Tm t F w / F w + η := by simp only [G, ite_eq_right hw]
    have h1 : 0 < Tm t F w / F w := by
      rw [Tm_beg hj]; exact div_pos (div_pos p2 (by positivity)) p1
    have h2 := Real.log_le_log h1 (show Tm t F w / F w ≤ G w by
      rw [eG]; exact le_add_of_nonneg_right hη0.le)
    rw [Tm_beg hj, Real.log_div (div_pos p2 (by positivity)).ne' p1.ne',
      Real.log_div p2.ne' (by positivity), Real.log_pow] at h2
    change -Real.log (G w) ≤ _
    rw [nx_beg hj, kk_beg hj]
    linarith
  refine hle.trans (le_of_eq ?_)
  rw [integral_add (g := fun w => Real.log (F w) - Real.log (F (nx w)))
    (hβ.int.const_mul _) (i1.sub i2), integral_sub i1 i2, e, sub_self, add_zero,
    integral_const_mul]; rfl

end Ray
end DZ
end Kol
