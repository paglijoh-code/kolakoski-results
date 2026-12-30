import TowDom
import DkMaker

/-! # One ray of the Kolakoski recursion: the growth rate of the rows of almost every ray

`results/measures/one-ray`, Section 5. For almost every ray of the length law, (1/n) log |W_n| converges to one
constant. The proof applies Maker's theorem to independent double descents. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory

/-- The date after K double descents. -/
def tt : ℕ → Om → ℕ
  | 0, _ => 0
  | K + 1, w => (w 0).1 + 1 + tt K (sh1 w)

lemma le_tt (K : ℕ) : ∀ w, K ≤ tt K w := by
  induction K with
  | zero => exact fun _ => le_rfl
  | succ K ih => intro w; have := ih (sh1 w); rw [tt]; omega

lemma measurable_tt (K : ℕ) : Measurable (tt K) := by
  induction K with
  | zero => exact measurable_const
  | succ K ih =>
    exact ((measurable_of_countable (fun a : De => a.1 + 1)).comp (measurable_pi_apply 0)).add (ih.comp measurable_sh1)

/-- The increment of log |W| over one double descent. -/
noncomputable def gl (m : ℕ) (w : Om) : ℝ :=
  Real.log (LL (tt (m + 1) w) (Fi w)) - Real.log (LL (tt m (sh1 w)) (Fi (sh1 w)))

lemma measurable_LL (n : ℕ) : Measurable fun v : R => (LL n v : ℝ) := by
  have h : DepN n fun v : R => (LL n v : ℝ) := fun v w e => by
    beta_reduce; rw [LL, LL, DZ.Wt_congr e]
  exact h.measurable.mono (Fil.le n) le_rfl

lemma measurable_logL (m : ℕ) : Measurable fun w => Real.log (LL (tt m w) (Fi w)) := by
  have h : Measurable fun p : R × ℕ => (LL p.2 p.1 : ℝ) := measurable_from_prod_countable_left measurable_LL
  exact Real.measurable_log.comp (h.comp (measurable_Fi.prodMk (measurable_tt m)))

lemma measurable_gl (m : ℕ) : Measurable (gl m) :=
  (measurable_logL (m + 1)).sub ((measurable_logL m).comp measurable_sh1)

lemma gl_eq (m : ℕ) (w : Om) : gl m w = Real.log ((LL ((w 0).1 + 1 + tt m (sh1 w)) (put (w 0).1 (Fi (sh1 w))) : ℝ) /
    LL (tt m (sh1 w)) (Fi (sh1 w))) := by
  rw [Real.log_div (LL_real_pos _ _).ne' (LL_real_pos _ _).ne', gl, Fi_eq w, LL_Td]; rfl

lemma gl_nonneg (m : ℕ) (w : Om) : 0 ≤ gl m w := by
  rw [gl_eq]
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ (LL_real_pos _ _), one_mul]
  exact_mod_cast len_put _ _ _

lemma gl_le (m : ℕ) (w : Om) (h : Hd (w 0).1 (Fi (sh1 w)) ≠ ⊤) : gl m w ≤ Go w := by
  rw [gl_eq, Go]
  rcases Nat.eq_zero_or_pos (tt m (sh1 w)) with e | e
  · rw [e]
    have h1 := log_two_pow ((w 0).1 + 1 + 0) (put (w 0).1 (Fi (sh1 w)))
    have h0 : (LL 0 (Fi (sh1 w)) : ℝ) = 1 := by norm_num [LL, Wt]
    rw [h0, div_one]
    push_cast at h1
    have : 0 ≤ (Hd (w 0).1 (Fi (sh1 w))).toReal := ENNReal.toReal_nonneg
    linarith
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
    rw [hn]
    have h1 := log_fq_le (w 0).1 n (Fi (sh1 w)) h
    rw [fq] at h1
    have : (0 : ℝ) ≤ ((w 0).1 : ℝ) := Nat.cast_nonneg _
    linarith

lemma gl_conv : ∀ᵐ w ∂om, ∃ c, Tendsto (fun m => gl m w) atTop (𝓝 c) := by
  have h := ae_Fi (ae_all_iff.2 quot_conv)
  filter_upwards [mp_sh1.quasiMeasurePreserving.ae h] with w hw
  obtain ⟨c, hc⟩ := hw (w 0).1
  have ht : Tendsto (fun m => tt m (sh1 w)) atTop atTop := tendsto_atTop_mono (fun m => le_tt m _) tendsto_id
  have h1 := hc.comp ht
  have c1 : 1 ≤ c := ge_of_tendsto' hc fun r => by
    rw [le_div_iff₀ (LL_real_pos _ _), one_mul]
    exact_mod_cast len_put _ _ _
  refine ⟨Real.log c, ((Real.continuousAt_log (by linarith)).tendsto.comp h1).congr fun m => ?_⟩
  exact (gl_eq m w).symm

lemma gl_sum (h : ℕ) : ∀ w, ∑ i ∈ Finset.range h, gl (h - 1 - i) (sh1^[i] w) = Real.log (LL (tt h w) (Fi w)) := by
  induction h with
  | zero => intro w; norm_num [LL, Wt, tt]
  | succ h ih =>
    intro w
    rw [Finset.sum_range_succ']
    have e : ∀ i ∈ Finset.range h, gl (h + 1 - 1 - (i + 1)) (sh1^[i + 1] w) = gl (h - 1 - i) (sh1^[i] (sh1 w)) := fun i _ => by
      rw [Function.iterate_succ_apply]; congr 1; omega
    rw [Finset.sum_congr rfl e, ih]
    change _ + gl h w = _
    rw [gl]; ring

lemma tt_sum (h : ℕ) : ∀ w, ∑ i ∈ Finset.range h, (((sh1^[i] w) 0).1 + 1 : ℝ) = tt h w := by
  induction h with
  | zero => intro w; simp [tt]
  | succ h ih =>
    intro w
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply]
    rw [ih, tt, Function.iterate_zero_apply]; push_cast; ring

/-- **The rows of almost every ray grow at one exponential rate.** -/
theorem lyap : ∃ l : ℝ, ∀ᵐ v ∂nm, Tendsto (fun n : ℕ => Real.log (LL n v) / n) atTop (𝓝 l) := by
  obtain ⟨g0, m0, h0⟩ := measurable_limit_of_tendsto_metrizable_ae (fun m => (measurable_gl m).aemeasurable) gl_conv
  have hf : ∀ᵐ w ∂om, Hd (w 0).1 (Fi (sh1 w)) ≠ ⊤ :=
    (ae_lt_top Hd_meas Hd_fin).mono fun w h => h.ne
  have k1 := Dk.maker erg_sh1 measurable_gl m0 Go_int (hf.mono fun w h m => by
    rw [abs_of_nonneg (gl_nonneg m w)]; exact gl_le m w h) h0
  have mp : Measurable fun w : Om => ((w 0).1 + 1 : ℝ) :=
    (measurable_of_countable (fun a : De => (a.1 + 1 : ℝ))).comp (measurable_pi_apply 0)
  have k2 := Dk.maker erg_sh1 (g := fun _ => fun w : Om => ((w 0).1 + 1 : ℝ)) (fun _ => mp) mp lin_int
    (ae_of_all _ fun w _ => by rw [abs_of_nonneg (by positivity)]; linarith) (ae_of_all _ fun _ => tendsto_const_nhds)
  set A := ∫ w, g0 w ∂om
  set τ := ∫ w : Om, ((w 0).1 + 1 : ℝ) ∂om with hτ
  have ip : Integrable (fun w : Om => ((w 0).1 + 1 : ℝ)) om := (lin_int.sub (integrable_const 2)).congr
    (ae_of_all _ fun w => by simp only [Pi.sub_apply]; ring)
  have τ1 : 1 ≤ τ := by
    have := integral_mono (μ := om) (integrable_const (1 : ℝ)) ip fun w => by simp
    simpa using this
  refine ⟨A / τ, ?_⟩
  have ms : MeasurableSet {v : R | Tendsto (fun n : ℕ => Real.log (LL n v) / n) atTop (𝓝 (A / τ))} :=
    measurableSet_tendsto _ fun n => (Real.measurable_log.comp (measurable_LL n)).div_const _
  rw [← Fi_law, ae_map_iff measurable_Fi.aemeasurable ms]
  filter_upwards [k1, k2] with w w1 w2
  simp only [gl_sum] at w1
  simp only [tt_sum] at w2
  have tp : ∀ᶠ K in atTop, (0 : ℝ) < tt K w := (eventually_gt_atTop 0).mono fun K hK => by
    exact_mod_cast hK.trans_le (le_tt K w)
  refine tendsto_div_of_monotone_of_exists_subseq_tendsto_div (fun n => Real.log (LL n (Fi w))) _
    (monotone_nat_of_le_succ fun n => Real.log_le_log (LL_real_pos _ _) (ratio_bd n _).1) fun a ha => ⟨fun K => tt K w, ?_, ?_, ?_⟩
  · have r : Tendsto (fun K : ℕ => (tt (K + 1) w : ℝ) / tt K w) atTop (𝓝 1) := by
      have h1 := ((tendsto_add_atTop_iff_nat 1).2 w2).div w2 (by linarith)
      rw [div_self (by linarith)] at h1
      have h2 : Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ) / K) atTop (𝓝 1) := by
        have := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
        rw [inv_one] at this
        refine this.congr fun K => ?_
        rw [inv_div]; push_cast; rfl
      have h3 := h1.mul h2
      rw [one_mul] at h3
      refine h3.congr' ?_
      filter_upwards [tp, eventually_gt_atTop 0] with K k1 k2
      have : (0 : ℝ) < K := by exact_mod_cast k2
      have : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
      simp only [Pi.div_apply]
      field_simp
    filter_upwards [r.eventually_lt_const ha, tp] with K h1 h2
    exact ((div_lt_iff₀ h2).1 h1).le
  · exact tendsto_atTop_mono (fun K => le_tt K w) tendsto_id
  · refine (w1.div w2 (by linarith)).congr' ?_
    filter_upwards [tp, eventually_gt_atTop 0] with K k1 k2
    have : (0 : ℝ) < K := by exact_mod_cast k2
    simp only [Pi.div_apply]
    field_simp

end Kol.Tow
