import RgSurv

/-!
# structure/decoding-group-random-elements, Theorem H: the limit law of the split
-/

namespace Kol.Rg
open Finset
open Kol.Fx
open MeasureTheory
open ProbabilityTheory
open Filter

/-- The limit of Pr(D/n > t) under the survivor pair law. -/
noncomputable def Hs (t : ℝ) : ℝ := 2*(1-t)*(-Real.log (1-t)-t)/t^2

lemma tend_inv {b : ℝ} (hb : 0 < b) : Tendsto (fun u : ℝ => 1/(1+b*u)) atTop (nhds 0) := by
  refine Tendsto.const_div_atTop ?_ 1
  exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hb)

/-- 8a∫₀^∞ u du/((1 + 2u)²(1 + 2au)) for 0 < a < 1, a = 1 − s. -/
lemma int_s {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    IntegrableOn (fun u => 8*u*((1-s)/((1+2*u)^2*(1+2*(1-s)*u)))) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0:ℝ), 8*u*((1-s)/((1+2*u)^2*(1+2*(1-s)*u))) = Hs s := by
  have a0 : 0 < 1-s := by linarith
  let G : ℝ → ℝ := fun u => 2*(1-s)*((Real.log (1+2*u)-Real.log (1+2*(1-s)*u))/s^2+1/(1+2*u)/s)
  have P : ∀ u : ℝ, 0 ≤ u → 0 < 1+2*u := fun u hu => by linarith
  have Q : ∀ u : ℝ, 0 ≤ u → 0 < 1+2*(1-s)*u := fun u hu => by positivity
  have d : ∀ u ∈ Set.Ici (0:ℝ), HasDerivAt G (8*u*((1-s)/((1+2*u)^2*(1+2*(1-s)*u)))) u := fun u hu => by
    have p := P u hu
    have q := Q u hu
    have l1 : HasDerivAt (fun u : ℝ => 1+2*u) (2*1) u := ((hasDerivAt_id' u).const_mul 2).const_add 1
    have l2 : HasDerivAt (fun u : ℝ => 1+2*(1-s)*u) (2*(1-s)*1) u :=
      ((hasDerivAt_id' u).const_mul (2*(1-s))).const_add 1
    have v := ((((l1.log p.ne').sub (l2.log q.ne')).div_const (s^2)).add
      (((hasDerivAt_const u (1:ℝ)).fun_div l1 p.ne').div_const s)).const_mul (2*(1-s))
    refine HasDerivAt.congr_deriv (f := G) v ?_
    have p' := p.ne'
    have q' := q.ne'
    have s' := h0.ne'
    field_simp
    ring
  have pos : ∀ u ∈ Set.Ioi (0:ℝ), 0 ≤ 8*u*((1-s)/((1+2*u)^2*(1+2*(1-s)*u))) := fun u hu => by
    have hu : 0 < u := hu
    have := Q u hu.le
    positivity
  have lim : Tendsto G atTop (nhds (2*(1-s)*(-Real.log (1-s)/s^2+0/s))) := by
    refine Tendsto.const_mul _ (((?_ : Tendsto _ _ (nhds _)).div_const _).add
      ((tend_inv two_pos).div_const _))
    have r : Tendsto (fun u : ℝ => (1-s)+s*(1/(1+2*u))) atTop (nhds ((1-s)+s*0)) :=
      tendsto_const_nhds.add ((tend_inv two_pos).const_mul s)
    rw [mul_zero,add_zero] at r
    refine ((r.log a0.ne').neg).congr' (eventually_atTop.2 ⟨0,fun u hu => ?_⟩)
    have p := P u hu
    have q := Q u hu
    have e : (1-s)+s*(1/(1+2*u)) = (1+2*(1-s)*u)/(1+2*u) := by
      have := p.ne'
      field_simp; ring
    rw [e,Real.log_div q.ne' p.ne']; ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d pos lim,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d pos lim]
  have g0 : G 0 = 2*(1-s)*(1/s) := by simp [G]
  rw [g0]
  unfold Hs
  field_simp; ring

/-- The total mass: ∫₀^∞ 8u du/(1 + 2u)³ = 1. -/
lemma int_z : IntegrableOn (fun u : ℝ => 8*u*(1/(1+2*u)^3)) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0:ℝ), 8*u*(1/(1+2*u)^3) = 1 := by
  let G : ℝ → ℝ := fun u => 1/(1+2*u)*(1/(1+2*u))-2*(1/(1+2*u))
  have d : ∀ u ∈ Set.Ici (0:ℝ), HasDerivAt G (8*u*(1/(1+2*u)^3)) u := fun u hu => by
    have hu : 0 ≤ u := hu
    have p : 0 < 1+2*u := by linarith
    have l1 : HasDerivAt (fun u : ℝ => 1+2*u) (2*1) u := ((hasDerivAt_id' u).const_mul 2).const_add 1
    have w := (hasDerivAt_const u (1:ℝ)).fun_div l1 p.ne'
    refine HasDerivAt.congr_deriv (f := G) ((w.mul w).sub (w.const_mul 2)) ?_
    have p' := p.ne'
    field_simp
    ring
  have pos : ∀ u ∈ Set.Ioi (0:ℝ), 0 ≤ 8*u*(1/(1+2*u)^3) := fun u hu => by
    have hu : 0 < u := hu
    positivity
  have lim : Tendsto G atTop (nhds (0*0-2*0)) :=
    ((tend_inv two_pos).mul (tend_inv two_pos)).sub ((tend_inv two_pos).const_mul 2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d pos lim,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d pos lim]
  simp [G]; norm_num

/-- 8/x² = ∫₀^∞ 8ue^{−ux}du. -/
lemma inv_sq_int {x : ℝ} (hx : 0 < x) :
    ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (8*u*Real.exp (-(u*x))) = ENNReal.ofReal (8/x^2) := by
  have e := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos hx
  have c : ∀ u ∈ Set.Ioi (0:ℝ), 8*u*Real.exp (-(u*x)) = 8*(u^((2:ℝ)-1)*Real.exp (-(x*u))) := fun u _ => by
    rw [show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,mul_comm u x]; ring
  have G2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have v : ∫ u in Set.Ioi (0:ℝ), 8*u*Real.exp (-(u*x)) = 8/x^2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi c,integral_const_mul,e,G2]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    field_simp
  have i : IntegrableOn (fun u : ℝ => 8*u*Real.exp (-(u*x))) (Set.Ioi 0) := by
    by_contra h
    have := integral_undef h
    rw [this] at v
    have : 0 < 8/x^2 := by positivity
    linarith
  rw [← v,ofReal_integral_eq_lintegral_ofReal i]
  exact (ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
    have hu : 0 < u := hu
    change 0 ≤ 8*u*Real.exp (-(u*x)); positivity

/-- The size is positive under the limit law. -/
lemma Qn_pos : ∀ᵐ p ∂Qn, p ∈ Dm ∧ 0 < p.1 := by
  have a : ∀ᵐ x ∂Gm 2, x ≠ 0 := by
    have : Gm 2 ≪ volume := by unfold Gm gammaMeasure; exact withDensity_absolutelyContinuous _ _
    exact this.ae_le (Measure.ae_ne volume 0)
  have b : ∀ᵐ q ∂XYT, q.1.1 ≠ 0 := by
    unfold XYT
    exact (Measure.quasiMeasurePreserving_fst (μ := (Gm 2).prod (Gm 2))
      (ν := volume.restrict (Set.Icc (0:ℝ) 1))).ae ((Measure.quasiMeasurePreserving_fst (μ := Gm 2) (ν := Gm 2)).ae a)
  have m0 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_lt measurable_const measurable_fst
  have m1 : MeasurableSet (Dm ∩ {p : ℝ × ℝ | 0 < p.1}) := Dm_meas.inter m0
  have m : MeasurableSet {p : ℝ × ℝ | p ∈ Dm ∧ 0 < p.1} := m1
  refine (ae_map_iff mk_cont.measurable.aemeasurable m).2 ((XYT_ae.and b).mono fun q h => ?_)
  obtain ⟨h,z⟩ := h
  have y := mul_nonneg (sub_nonneg.2 h.2.2) h.1.2
  have x := lt_of_le_of_ne h.1.1 (Ne.symm z)
  exact ⟨⟨add_nonneg h.1.1 y,h.2⟩,add_pos_of_pos_of_nonneg x y⟩

/-- Tonelli: the 8/x²-weighted mass of a set of splits. -/
lemma mass {ψ : ℝ → ℝ} (m : Measurable ψ) (h0 : ∀ t, 0 ≤ ψ t) (h1 : ∀ t, ψ t ≤ 1) :
    ∫⁻ p, ENNReal.ofReal (8/p.1^2*ψ p.2) ∂Qn =
      ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (8*u*∫ t in (0:ℝ)..1, ψ t*dens u t) := by
  have s1 : ∫⁻ p, ENNReal.ofReal (8/p.1^2*ψ p.2) ∂Qn =
      ∫⁻ p, (∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (8*u*(Real.exp (-(u*p.1))*ψ p.2))) ∂Qn := by
    refine lintegral_congr_ae (Qn_pos.mono fun p hp => ?_)
    beta_reduce
    rw [ENNReal.ofReal_mul (by positivity),← inv_sq_int hp.2,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    rw [← ENNReal.ofReal_mul' (h0 _)]; congr 1; ring
  rw [s1,lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : 0 < u := hu
  have c : Measurable fun p : ℝ × ℝ => Real.exp (-(u*p.1))*ψ p.2 := by fun_prop
  have b : ∀ t ∈ Set.Icc (0:ℝ) 1, |ψ t| ≤ 1 := fun t _ => by rw [abs_of_nonneg (h0 t)]; exact h1 t
  have i : Integrable (fun p : ℝ × ℝ => Real.exp (-(u*p.1))*ψ p.2) Qn := by
    refine Integrable.of_bound c.aestronglyMeasurable 1 (Qn_ae.mono fun p hp => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans (b _ hp.2)
    have := mul_nonneg hu.le hp.1
    linarith
  rw [← Qn_laplace hu.le m b,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (i.const_mul _)]
  exact Eventually.of_forall fun p => mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (h0 _))

lemma to_real {g : ℝ → ℝ} (i : IntegrableOn g (Set.Ioi 0)) (p : ∀ u ∈ Set.Ioi (0:ℝ), 0 ≤ g u) :
    ∫⁻ u in Set.Ioi (0:ℝ), ENNReal.ofReal (g u) = ENNReal.ofReal (∫ u in Set.Ioi (0:ℝ), g u) :=
  (ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_mem measurableSet_Ioi).mono p)).symm

/-- 1{t > s}. -/
noncomputable def up (s t : ℝ) : ℝ := if s < t then 1 else 0
lemma up_meas (s : ℝ) : Measurable (up s) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const
lemma up_01 (s t : ℝ) : 0 ≤ up s t ∧ up s t ≤ 1 := by unfold up; split_ifs <;> norm_num

lemma mass_one : ∫⁻ p, ENNReal.ofReal (8/p.1^2) ∂Qn = 1 := by
  have := mass (ψ := fun _ => 1) measurable_const (fun _ => zero_le_one) fun _ => le_rfl
  simp only [mul_one] at this
  rw [this]
  have e : ∀ u ∈ Set.Ioi (0:ℝ), ENNReal.ofReal (8*u*∫ t in (0:ℝ)..1, 1*dens u t) =
      ENNReal.ofReal (8*u*(1/(1+2*u)^3)) := fun u hu => by
    have hu : 0 < u := hu
    simp only [one_mul]
    rw [dens_int hu.le zero_le_one,sub_zero,mul_one]
    congr 2
  rw [setLIntegral_congr_fun measurableSet_Ioi e,to_real int_z.1 (fun u hu => by
    have hu : 0 < u := hu
    positivity),int_z.2,ENNReal.ofReal_one]

lemma mass_up {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    ∫⁻ p, ENNReal.ofReal (8/p.1^2*up s p.2) ∂Qn = ENNReal.ofReal (Hs s) := by
  rw [mass (up_meas s) (fun t => (up_01 s t).1) fun t => (up_01 s t).2]
  have e : ∀ u ∈ Set.Ioi (0:ℝ), ENNReal.ofReal (8*u*∫ t in (0:ℝ)..1, up s t*dens u t) =
      ENNReal.ofReal (8*u*((1-s)/((1+2*u)^2*(1+2*(1-s)*u)))) := fun u hu => by
    have hu : 0 < u := hu
    rw [← dens_int hu.le h1.le]
    congr 2
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le h1.le]
    have ind : (fun t => up s t*dens u t) = Set.indicator (Set.Ioi s) (dens u) := by
      funext t; unfold up
      by_cases h : s < t
      · rw [ite_eq_left h,one_mul,Set.indicator_of_mem (show t ∈ Set.Ioi s from h)]
      · rw [ite_eq_right h,zero_mul,Set.indicator_of_notMem (show t ∉ Set.Ioi s from h)]
    rw [ind,setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext t
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h0.trans h.1,h.2⟩,h.1⟩⟩
  rw [setLIntegral_congr_fun measurableSet_Ioi e,to_real (int_s h0 h1).1 (fun u hu => by
    have hu : 0 < u := hu
    have : 0 < 1-s := by linarith
    positivity),(int_s h0 h1).2]

lemma w_meas : Measurable fun p : ℝ × ℝ => 8/p.1^2 := by fun_prop
lemma w_int : Integrable (fun p : ℝ × ℝ => 8/p.1^2) Qn := by
  refine ⟨w_meas.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => by positivity),mass_one]
  exact ENNReal.one_lt_top

/-- The limit functional ∫ (8/x²)ψ(t) dQ(x, t). -/
noncomputable def lH (ψ : ℝ → ℝ) : ℝ := ∫ p, 8/p.1^2*ψ p.2 ∂Qn
lemma lH_int {ψ : ℝ → ℝ} (m : Measurable ψ) {B : ℝ} (hB : ∀ t, |ψ t| ≤ B) :
    Integrable (fun p : ℝ × ℝ => 8/p.1^2*ψ p.2) Qn :=
  w_int.mul_bdd (c := B) (m.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun p => hB p.2)
lemma Hs_nonneg {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 ≤ Hs s := by
  have a : 0 < 1-s := by linarith
  have := Real.log_le_sub_one_of_pos a
  unfold Hs
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
lemma lH_up {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : lH (up s) = Hs s := by
  unfold lH
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun p : ℝ × ℝ => 8/p.1^2*up s p.2) (Eventually.of_forall fun p =>
    mul_nonneg (by positivity) (up_01 s p.2).1) (w_meas.mul ((up_meas s).comp measurable_snd)).aestronglyMeasurable,
    mass_up h0 h1,ENNReal.toReal_ofReal (Hs_nonneg h0 h1)]
lemma lH_mono {ψ χ : ℝ → ℝ} (m : Measurable ψ) (m' : Measurable χ) {B B' : ℝ} (hB : ∀ t, |ψ t| ≤ B)
    (hB' : ∀ t, |χ t| ≤ B') (h : ∀ t, ψ t ≤ χ t) : lH ψ ≤ lH χ :=
  integral_mono (lH_int m hB) (lH_int m' hB') fun p => mul_le_mul_of_nonneg_left (h _) (by positivity)

/-- **Theorem H, convergence in law**: under the survivor pair law, E ψ(D/n) → ∫(8/x²)ψ(t)dQ. -/
theorem theorem_H_law {ψ : ℝ → ℝ} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ t, |ψ t| ≤ B) :
    Tendsto (fun n => rE n fun _ k => ψ ((k:ℝ)/n)) atTop (nhds (lH ψ)) := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have cut : Tendsto (fun N : ℕ => ∫ p, wE (1/((N:ℝ)+1)) p.1*ψ p.2 ∂Qn) atTop (nhds (lH ψ)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => 8/p.1^2*B) (fun N => ?_)
      (w_int.mul_const B) (fun N => Qn_pos.mono fun p hp => ?_) (Qn_pos.mono fun p hp => ?_)
    · exact (((wE_cont (by positivity)).comp continuous_fst).mul (hψ.comp continuous_snd)).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (wE_nonneg _ _)]
      refine mul_le_mul ?_ (hB _) (abs_nonneg _) (by positivity)
      unfold wE
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hp.2 2)
        (pow_le_pow_left₀ hp.2.le (le_max_left _ _) 2)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hp.2] with N h
      unfold wE; rw [max_eq_left h.le]
  rw [Metric.tendsto_atTop]
  intro ε he
  have t0 : Tendsto (fun N : ℕ => B*(6*(1/((N:ℝ)+1)))) atTop (nhds (B*(6*0))) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 6).const_mul B
  rw [mul_zero,mul_zero] at t0
  obtain ⟨N,h1,h2⟩ := ((Metric.tendsto_nhds.1 cut (ε/3) (by positivity)).and
    (t0.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  have r0 : 0 < 1/((N:ℝ)+1) := by positivity
  have q := theorem_E_law (f := fun p => wE (1/((N:ℝ)+1)) p.1*ψ p.2)
    (((wE_cont r0).comp continuous_fst).mul (hψ.comp continuous_snd)) (B := 8/(1/((N:ℝ)+1))^2*B) (fun p => by
      rw [abs_mul,abs_of_nonneg (wE_nonneg _ _)]
      exact mul_le_mul (wE_le r0 _) (hB _) (abs_nonneg _) (by positivity))
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((near_cut r0 B0).and (Metric.tendsto_nhds.1 q (ε/3) (by positivity)))
  refine ⟨M,fun n hn => ?_⟩
  obtain ⟨a,b⟩ := hM n hn
  have a := a ψ hB
  change |rE n (fun _ k => ψ ((k:ℝ)/n))-tE n (fun F k => wE (1/((N:ℝ)+1)) ((F:ℝ)/n)*ψ ((k:ℝ)/n))| ≤ _ at a
  rw [Real.dist_eq] at h1 b ⊢
  have c1 := abs_le.1 a
  have c2 := abs_lt.1 b
  have c3 := abs_lt.1 h1
  rw [abs_lt]; constructor <;> linarith [c1.1,c1.2,c2.1,c2.2,c3.1,c3.2]

/-- A ramp from 0 at a to 1 at b. -/
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t-a)/(b-a)))
lemma ramp_cont (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop
lemma ramp_01 (a b t : ℝ) : 0 ≤ ramp a b t ∧ ramp a b t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
lemma ramp_le {a b : ℝ} (h : a < b) (t : ℝ) : ramp a b t ≤ up a t := by
  unfold up
  split_ifs with q
  · exact (ramp_01 a b t).2
  · refine max_le le_rfl ((min_le_right _ _).trans ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
lemma le_ramp {a b : ℝ} (h : a < b) (t : ℝ) : up b t ≤ ramp a b t := by
  unfold up
  split_ifs with q
  · refine le_max_of_le_right (le_min le_rfl ?_)
    rw [le_div_iff₀ (by linarith)]; linarith
  · exact (ramp_01 a b t).1

lemma Hs_cont {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ContinuousAt Hs s := by
  unfold Hs
  have a : 1-s ≠ 0 := by linarith
  have l : ContinuousAt (fun t : ℝ => Real.log (1-t)) s :=
    ContinuousAt.log (by fun_prop) a
  have c1 : ContinuousAt (fun t : ℝ => 2*(1-t)) s := Continuous.continuousAt (by fun_prop)
  have c2 : ContinuousAt (fun t : ℝ => t^2) s := Continuous.continuousAt (by fun_prop)
  exact (c1.mul (l.neg.sub continuousAt_id)).div c2 (pow_pos h0 2).ne'

/-- **Theorem H (split; survivor pair law)**: for 0 < t < 1,
Pr(D/n > t) → 2(1 − t)(−log(1 − t) − t)/t². -/
theorem theorem_H {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Tendsto (fun n => rE n fun _ k => if t < (k:ℝ)/n then 1 else 0) atTop
      (nhds (2*(1-t)*(-Real.log (1-t)-t)/t^2)) := by
  change Tendsto _ _ (nhds (Hs t))
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.1 (Hs_cont h0 h1) (ε/2) (by positivity)
  obtain ⟨r,r0,r1,r2,r3⟩ : ∃ r, 0 < r ∧ r < δ ∧ r < t ∧ r < 1-t := by
    refine ⟨min δ (min t (1-t))/2,?_,?_,?_,?_⟩
    · have : 0 < min δ (min t (1-t)) := lt_min hδ (lt_min h0 (by linarith))
      linarith
    all_goals
      have p : 0 < min δ (min t (1-t)) := lt_min hδ (lt_min h0 (by linarith))
      have a := min_le_left δ (min t (1-t))
      have b := (min_le_right δ (min t (1-t))).trans (min_le_left _ _)
      have c := (min_le_right δ (min t (1-t))).trans (min_le_right _ _)
      linarith
  have ab : ∀ a b s, |ramp a b s| ≤ 1 := fun a b s => by
    rw [abs_of_nonneg (ramp_01 a b s).1]; exact (ramp_01 a b s).2
  have ub : ∀ a s, |up a s| ≤ 1 := fun a s => by
    rw [abs_of_nonneg (up_01 a s).1]; exact (up_01 a s).2
  have lo := theorem_H_law (ramp_cont t (t+r)) (ab t (t+r))
  have hi := theorem_H_law (ramp_cont (t-r) t) (ab (t-r) t)
  have l1 : Hs (t+r) ≤ lH (ramp t (t+r)) := by
    rw [← lH_up (by linarith) (by linarith)]
    exact lH_mono (up_meas _) (ramp_cont _ _).measurable (ub _) (ab _ _) (le_ramp (by linarith))
  have l2 : lH (ramp (t-r) t) ≤ Hs (t-r) := by
    rw [← lH_up (by linarith) (by linarith)]
    exact lH_mono (ramp_cont _ _).measurable (up_meas _) (ab _ _) (ub _) (ramp_le (by linarith))
  have k1 := hc (x := t+r) (by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos r0]; exact r1)
  have k2 := hc (x := t-r) (by
    rw [Real.dist_eq,show t-r-t = -r by ring,abs_neg,abs_of_pos r0]; exact r1)
  rw [Real.dist_eq] at k1 k2
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((Metric.tendsto_nhds.1 lo (ε/2) (by positivity)).and
    (Metric.tendsto_nhds.1 hi (ε/2) (by positivity))).and (eventually_ge_atTop 2))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨⟨a,b⟩,n2⟩ := hN n hn
  rw [Real.dist_eq] at a b ⊢
  have m1 : rE n (fun _ k => ramp t (t+r) ((k:ℝ)/n)) ≤ rE n fun _ k => if t < (k:ℝ)/n then 1 else 0 :=
    rA_mono n2 (f := fun p => ramp t (t+r) p.2) (g := fun p => up t p.2) fun p _ => ramp_le (by linarith) _
  have m2 : rE n (fun _ k => if t < (k:ℝ)/n then 1 else 0) ≤ rE n fun _ k => ramp (t-r) t ((k:ℝ)/n) :=
    rA_mono n2 (f := fun p => up t p.2) (g := fun p => ramp (t-r) t p.2) fun p _ => le_ramp (by linarith) _
  have c1 := abs_lt.1 a
  have c2 := abs_lt.1 b
  have c3 := abs_lt.1 k1
  have c4 := abs_lt.1 k2
  rw [abs_lt]; constructor <;> linarith [c1.1,c1.2,c2.1,c2.2,c3.1,c3.2,c4.1,c4.2]

/-- Under the survivor pair law Pr(D/n > 1/2) tends to 4 log 2 − 2. -/
theorem H_half : Tendsto (fun n => rE n fun _ k => if (1/2:ℝ) < (k:ℝ)/n then 1 else 0) atTop
    (nhds (4*Real.log 2-2)) := by
  have := theorem_H (t := 1/2) (by norm_num) (by norm_num)
  convert this using 2
  rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num,Real.log_inv]; ring

#print axioms theorem_H
#print axioms H_half
end Kol.Rg
