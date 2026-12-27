import DkTile
import DkMaker
import FLMass

/-! dekking-law, (7.3) and Theorem 6.1(a): the tile lengths grow at the rate `gam`. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law}

lemma tele {F v : ℤ → ℤ} (h : ∀ k, F (k+1) = F k+v k) {a b : ℤ} (ab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, v k = F b-F a := by
  obtain ⟨n,rfl⟩ := Int.le.dest ab
  clear ab
  induction n with
  | zero => simp
  | succ n ih =>
    have : Finset.Ico a (a+(n+1:ℕ)) = insert (a+(n:ℤ)) (Finset.Ico a (a+(n:ℤ))) := by
      ext z; simp only [Finset.mem_insert,Finset.mem_Ico]; omega
    rw [this,Finset.sum_insert (by simp),ih]
    have := h (a+n)
    rw [show a+((n+1:ℕ):ℤ) = a+n+1 by push_cast; ring,this]; ring

/-- The mean letter of the j-tile. -/
noncomputable def rho (j : ℕ) (x : ℤ → Bool) : ℝ := tileAvg j TZ.lt x

lemma measurable_rho (j : ℕ) : Measurable (rho j) := measurable_tileAvg j measurable_lt

lemma rho_bounds (j : ℕ) (hx : x ∈ Xs) : 1 ≤ rho j x ∧ rho j x ≤ 2 := by
  have p := ln_pos j hx
  have c := card_tile j hx
  unfold rho tileAvg
  rw [le_div_iff₀ p,div_le_iff₀ p,← c]
  constructor
  · have := Finset.sum_le_sum fun z (_ : z ∈ Finset.Ico (tl j x) (th j x)) => (lt_bounds (zsh z x)).1
    simpa using this
  · have := Finset.sum_le_sum fun z (_ : z ∈ Finset.Ico (tl j x) (th j x)) => (lt_bounds (zsh z x)).2
    rw [Finset.sum_const,nsmul_eq_mul] at this; linarith

lemma ln_zero : ln 0 x = 1 := by
  change (((1:ℤ)-0 : ℤ):ℝ) = 1; norm_num

/-- One step of (7.3). -/
lemma ln_step (m : ℕ) (hx : x ∈ Xs) : ln (m+1) x = ln m (DD x)*rho m (DD x) := by
  have hN := noTri_hd (noTri_of_mem_Xs hx)
  have h0 := isRS_hd (noTri_of_mem_Xs hx)
  have t := tl_nonpos_th_pos m (DD_mem_Xs hx)
  have k := tele (F := rs (hd x)) (v := fun k => (val (DD x k) : ℤ)) (fun k => rs_succ_eq hN h0 k)
    (show tl m (DD x) ≤ th m (DD x) by omega)
  have p := (ln_pos m (DD_mem_Xs hx)).ne'
  rw [rho,tileAvg,mul_div_cancel₀ _ p]
  have e : ln (m+1) x = ((rs (hd x) (th m (DD x))-rs (hd x) (tl m (DD x)) : ℤ):ℝ) := by
    change (((st x+rs (hd x) (th m (DD x)))-(st x+rs (hd x) (tl m (DD x))) : ℤ):ℝ) = _
    congr 1; ring
  rw [e,← k]; push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [TZ.lt,zsh_apply,zero_add]

/-- **(7.3)**: log L_h is a sum of logarithms of mean letters. -/
theorem log_ln (h : ℕ) (hx : x ∈ Xs) : Real.log (ln h x) =
    ∑ i ∈ Finset.range h, Real.log (rho (h-1-i) (DD^[i] (DD x))) := by
  induction h generalizing x with
  | zero => rw [ln_zero]; simp
  | succ h ih =>
    have p := ln_pos h (DD_mem_Xs hx)
    have q := (rho_bounds h (DD_mem_Xs hx)).1
    rw [ln_step h hx,Real.log_mul p.ne' (by linarith),ih (DD_mem_Xs hx),Finset.sum_range_succ']
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show h+1-1-(i+1) = h-1-i by omega,Function.iterate_succ_apply]

lemma zsh_neg_iterate (n : ℕ) (x : ℤ → Bool) : (zsh (-1))^[n] x = zsh (-(n:ℤ)) x := by
  induction n generalizing x with
  | zero => funext z; simp [zsh]
  | succ n ih =>
    rw [Function.iterate_succ_apply,ih,zsh_zsh]; congr 1; push_cast; ring

lemma ergodic_neg (h : Gd η) : Ergodic (zsh (-1)) η := by
  refine .of_preimage_eq (mp_zsh h.1 (-1)) fun S hS e => ?_
  have e' : zsh 1 ⁻¹' S = S := by
    conv_lhs => rw [← e]
    ext x
    change zsh (-1) (zsh 1 x) ∈ S ↔ _
    rw [zsh_zsh]; norm_num [zsh_zero]
  have := MX.prob h.1
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases erg_or h.2 (A := S) ⟨hS,e'⟩ with a | a
  · exact .inl (ae_eq_empty.2 a)
  · exact .inr (ae_eq_univ.2 a)

lemma ln_tendsto (h : η ∈ MX) : ∀ᵐ x ∂η, Tendsto (fun j => ((th j x-tl j x : ℤ):ℝ)) atTop atTop := by
  filter_upwards [ae_exhaust h,ae_Xs h] with x a hx
  refine tendsto_atTop_atTop_of_monotone (monotone_nat_of_le_succ fun m => ?_) fun b => ?_
  · have := tile_mono m hx
    exact_mod_cast (by omega : th m x-tl m x ≤ th (m+1) x-tl (m+1) x)
  · obtain ⟨R,hR⟩ := exists_nat_ge b
    obtain ⟨m,hm⟩ := a R
    refine ⟨m,hR.trans ?_⟩
    exact_mod_cast (by omega : (R:ℤ) ≤ th m x-tl m x)

/-- In an ergodic law the mean letter of the tiles tends to the mean letter of the law. -/
theorem rho_tendsto (h : Gd η) : ∀ᵐ x ∂η, Tendsto (fun j => rho j x) atTop (𝓝 (mb η)) := by
  have := MX.prob h.1
  have i : Integrable TZ.lt η := .of_bound measurable_lt.aestronglyMeasurable 2 (.of_forall fun x => by
    have := lt_bounds x
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]; exact this.2)
  filter_upwards [h.2.ae_tendsto_birkhoffAverage i,(ergodic_neg h).ae_tendsto_birkhoffAverage i,
    ln_tendsto h.1,ae_Xs h.1] with x a b c hx
  rw [integral_lt h.1] at a b
  simp only [birk_eq,zsh_one_iterate,zsh_neg_iterate] at a b
  exact ends_avg (s := fun z => TZ.lt (zsh z x)) a b (fun j => (tl_nonpos_th_pos j hx).1)
    (fun j => (tl_nonpos_th_pos j hx).2.le) c

/-- The mean letter of the component. -/
noncomputable def mk (x : ℤ → Bool) : ℝ := mb (Kp x)
lemma measurable_mk : Measurable mk := measurable_mb.comp measurable_Kp

/-- A property of almost every point of almost every component. -/
lemma ae_comp {p : (ℤ → Bool) → Prop} (hp : MeasurableSet {x | p x})
    (h : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, p x) : ∀ᵐ x ∂nu, p x := by
  have a : nu {x | p x}ᶜ = 0 := by
    rw [← bind_cK (μ := nu),Measure.bind_apply hp.compl (cK nu).aemeasurable,
      lintegral_eq_zero_iff ((cK nu).measurable_coe hp.compl)]
    filter_upwards [h] with ω a
    exact ae_iff.1 a
  exact ae_iff.2 a

/-- Almost every component is the component of almost all of its points. -/
lemma kp_self : ∀ᵐ ω ∂nu, ∀ᵐ x ∂Kp ω, Kp x = Kp ω :=
  nu_mem.2.1.ae_condExpKernel_eq_of_ergodic bind_cK (cK_ergodic nu_mem)

lemma rho_nu : ∀ᵐ x ∂nu, Tendsto (fun j => rho j x) atTop (𝓝 (mk x)) := by
  refine ae_comp (measurableSet_tendsto_fun measurable_rho measurable_mk) ?_
  filter_upwards [kp_good,kp_self] with ω a b
  filter_upwards [rho_tendsto a,b] with x c d
  rwa [mk,d]

lemma mk_bounds : ∀ᵐ x ∂nu, 4/3 ≤ mk x ∧ mk x ≤ 5/3 := kp_good.mono fun _ h => mb_bounds h.1

/-- The growth constant γ: the mean of log m̄ over the components of the derived point. -/
noncomputable def gam : ℝ := ∫ y, Real.log (mk y) ∂np

/-- **Theorem 6.1(a)**: the tiles grow like exp(γh), almost surely. -/
theorem growth : ∀ᵐ x ∂nu, Tendsto (fun h : ℕ => Real.log (ln h x)/h) atTop (𝓝 gam) := by
  have X : ∀ᵐ y ∂np, y ∈ Xs := (np_ae DZ.isClosed_Xs.measurableSet).2 (ae_Xs nu_mem)
  have T : ∀ᵐ y ∂np, Tendsto (fun j => rho j y) atTop (𝓝 (mk y)) :=
    (np_ae (measurableSet_tendsto_fun measurable_rho measurable_mk)).2 rho_nu
  have B : ∀ᵐ y ∂np, 4/3 ≤ mk y ∧ mk y ≤ 5/3 :=
    (np_ae ((measurableSet_le measurable_const measurable_mk).inter
      (measurableSet_le measurable_mk measurable_const))).2 mk_bounds
  have M := maker np_ergodic (g := fun j y => Real.log (rho j y)) (g0 := fun y => Real.log (mk y))
    (G := fun _ => Real.log 2) (fun j => (measurable_rho j).log) measurable_mk.log (integrable_const _)
    (by
      filter_upwards [X] with y hy j
      have b := rho_bounds j hy
      rw [abs_of_nonneg (Real.log_nonneg b.1)]
      exact Real.log_le_log (by linarith) b.2)
    (by
      filter_upwards [T,B] with y a b
      exact a.log (by linarith))
  filter_upwards [ae_of_ae_map measurable_DD.aemeasurable M,ae_Xs nu_mem] with x a hx
  refine a.congr fun h => ?_
  rw [log_ln h hx]

lemma log_ln_bounds (h : ℕ) (hx : x ∈ Xs) : 0 ≤ Real.log (ln h x) ∧ Real.log (ln h x) ≤ h*Real.log 2 := by
  have b (j : ℕ) {y : ℤ → Bool} (hy : y ∈ Xs) : 0 ≤ Real.log (rho j y) ∧ Real.log (rho j y) ≤ Real.log 2 := by
    have := rho_bounds j hy
    exact ⟨Real.log_nonneg this.1,Real.log_le_log (by linarith) this.2⟩
  have o (i : ℕ) : DD^[i] (DD x) ∈ Xs := by
    rw [← Function.iterate_succ_apply]
    induction i with
    | zero => exact DD_mem_Xs hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact DD_mem_Xs ih
  rw [log_ln h hx]
  refine ⟨Finset.sum_nonneg fun i _ => (b _ (o i)).1,?_⟩
  refine (Finset.sum_le_sum fun i _ => (b _ (o i)).2).trans (le_of_eq (by simp))

/-- **Theorem 6.1(a), in the mean of every order.** -/
theorem growth_Lp {p : ℝ} (hp : 0 < p) :
    Tendsto (fun h : ℕ => ∫ x, |Real.log (ln h x)/h-gam|^p ∂nu) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := nu)
    (F := fun (h : ℕ) x => |Real.log (ln h x)/h-gam|^p) (f := fun _ => (0:ℝ))
    (fun _ => (Real.log 2+|gam|)^p)
    (fun h => ((continuous_abs.measurable.comp (((measurable_ln h).log.div_const _).sub_const _)).pow_const
      p).aestronglyMeasurable) (integrable_const _)
    (fun h => by
      filter_upwards [ae_Xs nu_mem] with x hx
      have b := log_ln_bounds h hx
      have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have c : |Real.log (ln h x)/h| ≤ Real.log 2 := by
        rw [abs_of_nonneg (div_nonneg b.1 (Nat.cast_nonneg _))]
        exact div_le_of_le_mul₀ (Nat.cast_nonneg _) l2 (by linarith)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) hp.le)
    (by
      filter_upwards [growth] with x a
      have := ((a.sub_const gam).abs).rpow_const (p := p) (Or.inr hp.le)
      simpa [Real.zero_rpow hp.ne'] using this)
  simpa using this

/-- E log L_h / h → γ. -/
theorem growth_mean : Tendsto (fun h : ℕ => (∫ x, Real.log (ln h x) ∂nu)/h) atTop (𝓝 gam) := by
  have := tendsto_integral_of_dominated_convergence (μ := nu)
    (F := fun (h : ℕ) x => Real.log (ln h x)/h) (f := fun _ => gam) (fun _ => Real.log 2)
    (fun h => ((measurable_ln h).log.div_const _).aestronglyMeasurable) (integrable_const _)
    (fun h => by
      filter_upwards [ae_Xs nu_mem] with x hx
      have b := log_ln_bounds h hx
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg b.1 (Nat.cast_nonneg _))]
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)) (by linarith)) growth
  simpa [integral_div] using this

end Kol.Dk
#print axioms Kol.Dk.growth
#print axioms Kol.Dk.growth_Lp
#print axioms Kol.Dk.growth_mean
