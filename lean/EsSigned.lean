import EsTwo

/-! even-stretches, Theorem 2: the three typical estimates and the conclusion. -/
namespace Kol.Es
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.Sr (Fm fm_kz ms log_ln_int kz_const fq fq_nonneg fq_sum fq_pos meas_fq meas_key measurable_ph)
variable {x : ℤ → Bool} {η : Law}

/-- p as a function of the types of the tile and of the cell. -/
noncomputable def PT (n d : ℕ) (T u : List Bool) : ℝ :=
  qq d T u*Lty (T.take (d+1))*Lty u/Lty T*(if u.length = n+1 then 1 else 0)
lemma PT_nonneg (n d : ℕ) (T u : List Bool) : 0 ≤ PT n d T u := by
  have := qq_nonneg d T u
  unfold PT; split_ifs <;> positivity
lemma pt_PT (n d : ℕ) (hx : x ∈ Xs) {u : List Bool} (h : u ∈ KS n) :
    Sr.pt n (n+d) u x = PT n d (kz (n+d) x) u := by
  have l := ln_pos (n+d) hx
  rw [PT,ite_eq_left (mem_KS.1 h),mul_one,← ln_eq (n+d) hx,eq_div_iff l.ne',three_one n d hx u]
lemma pp_PT (n d : ℕ) (hx : x ∈ Xs) : pp n d x = PT n d (kz (n+d) x) (kz n x) :=
  pt_PT n d hx (kz_mem_KS n x)

/-- f(u)/p. -/
noncomputable def GG (n d : ℕ) (x : ℤ → Bool) : ℝ :=
  fq (Kp x) n (kz n x)/PT n d (kz (n+d) x) (kz n x)

lemma GG_nonneg (n d : ℕ) (x : ℤ → Bool) : 0 ≤ GG n d x :=
  div_nonneg (fq_nonneg _ _) (PT_nonneg n d _ _)

lemma measurable_fr (n : ℕ) : Measurable fun x => fq (Kp x) n (kz n x) :=
  meas_key n (F := fun v x => fq (Kp x) n v) fun v => (meas_fq n v).comp measurable_Kp

lemma fq_le (hη : η ∈ MX) (n : ℕ) {v : List Bool} (h : v ∈ KS n) : fq η n v ≤ 1 := by
  rw [← fq_sum hη n]; exact Finset.single_le_sum (fun i _ => fq_nonneg n i) h

lemma GG_int (n d : ℕ) : Integrable (GG n d) nu := by
  have m := (fm_two n d).measurable fun p => PT n d p.1 p.2
  have i := int_two (η := nu) n d fun T u => 1/PT n d T u
  refine i.mono' ((measurable_fr n).div m).aestronglyMeasurable ?_
  filter_upwards [kp_good] with x g
  rw [Real.norm_eq_abs,abs_of_nonneg (GG_nonneg n d x)]
  exact div_le_div_of_nonneg_right (fq_le g.1 n (kz_mem_KS n x)) (PT_nonneg n d _ _)

/-- In one component the mean of f(u)/p is at most 1. -/
lemma GG_comp (hη : η ∈ MX) (n d : ℕ) :
    ∫ x, fq η n (kz n x)/PT n d (kz (n+d) x) (kz n x) ∂η ≤ 1 := by
  have := MX.prob hη
  have h := Nat.le_add_right n d
  have e := (fm_two n d).int_eq (μ := η) (S := KS (n+d) ×ˢ KS n)
    (fun x => Finset.mem_product.2 ⟨kz_mem_KS _ x,kz_mem_KS _ x⟩) fun p => fq η n p.2/PT n d p.1 p.2
  have b : ∀ T ∈ KS (n+d), ∀ u ∈ KS n, η.real {y | (kz (n+d) y,kz n y) = (T,u)}*(fq η n u/PT n d T u) ≤
      η.real (univ ∩ {y | kz (n+d) y = T})*fq η n u := by
    intro T _ u hu
    rw [univ_inter]
    have f0 := fq_nonneg (η := η) n u
    rcases (measureReal_nonneg (μ := η) (s := {y | (kz (n+d) y,kz n y) = (T,u)})).eq_or_lt with z | z
    · rw [← z,zero_mul]; positivity
    obtain ⟨x,hx,ex⟩ : ∃ x ∈ Xs, (kz (n+d) x,kz n x) = (T,u) := by
      by_contra q
      push Not at q
      refine z.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).2 (measure_eq_zero_iff_ae_notMem.2 ?_))
      filter_upwards [ae_Xs hη] with x hx using q x hx
    obtain ⟨rfl,rfl⟩ := Prod.mk_inj.1 ex
    have g := Sr.pt_mass hη h (fm_kz (n+d)) (kz_const _) (fun _ _ _ _ k => k) (kz n x) hx
    rw [pt_PT n d hx hu] at g
    have e1 : η.real {y | (kz (n+d) y,kz n y) = (kz (n+d) x,kz n x)} =
        PT n d (kz (n+d) x) (kz n x)*ms η (kz (n+d)) x := by
      rw [← g]; congr 1; ext y; simp only [mem_ofPred_eq,mem_inter_iff,Prod.mk_inj,and_comm]
    rw [e1] at z ⊢
    have p : PT n d (kz (n+d) x) (kz n x) ≠ 0 := by intro q; rw [q,zero_mul] at z; exact z.false
    refine le_of_eq ?_
    change _ = ms η (kz (n+d)) x*_
    field_simp
  change ∫ x, (fun p : List Bool × List Bool => fq η n p.2/PT n d p.1 p.2) (kz (n+d) x,kz n x) ∂η ≤ 1
  rw [e,Finset.sum_product]
  refine (Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun u hu => b T hT u hu).trans ?_
  simp only [← Finset.mul_sum,fq_sum hη,mul_one]
  rw [(fm_kz (n+d)).sum_mass (kz_mem_KS _),probReal_univ]

/-- 𝔼_P[f(u)/p] ≤ 1. -/
theorem GG_mean (n d : ℕ) : ∫ x, GG n d x ∂nu ≤ 1 := by
  rw [int_comp (GG_int n d)]
  have : ∫ _ : ℤ → Bool, (1:ℝ) ∂nu = 1 := by simp
  rw [← this]
  refine integral_mono_ae (Sr.inner_int (GG_int n d)) (integrable_const _) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (GG_comp g.1 n d)
  filter_upwards [s] with x a; rw [GG,a]

lemma fr_pos (n : ℕ) : ∀ᵐ x ∂nu, 0 < fq (Kp x) n (kz n x) := by
  refine ae_comp (measurableSet_lt measurable_const (measurable_fr n)) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  filter_upwards [s,fq_pos g.1 n] with x a b; rwa [a]

/-- −log p = −log f(u) + log(f(u)/p). -/
lemma pp_split (n d : ℕ) : ∀ᵐ x ∂nu, -Real.log (pp n d x) = Sr.ph n x+Real.log (GG n d x) := by
  filter_upwards [ae_Xs nu_mem,fr_pos n] with x hx f
  have p := pp_pos n d hx
  rw [GG,← pp_PT n d hx,Real.log_div f.ne' p.ne',Sr.ph]; ring

/-- 𝔼_P e^Y = 1. -/
theorem exp_YY (n d : ℕ) : ∫ x, Real.exp (YY n d x) ∂nu = 1 := by
  have e : ∀ᵐ x ∂nu, Real.exp (YY n d x) =
      (fun T u => (Lty T:ℝ)/(Lty (T.take (d+1))*Lty u)) (kz (n+d) x) (kz n x) := by
    filter_upwards [ae_Xs nu_mem] with x hx
    have a := ln_pos n hx
    have b := ln_pos (n+d) hx
    have c := ln_pos d (it_Xs' n hx)
    rw [YY,Real.exp_sub,Real.exp_sub,Real.exp_log a,Real.exp_log b,Real.exp_log c]
    change _ = (Lty (kz (n+d) x):ℝ)/(Lty ((kz (n+d) x).take (d+1))*Lty (kz n x))
    rw [kz_take,← ln_eq d (it_Xs' n hx),← ln_eq n hx,← ln_eq (n+d) hx,div_div]
  rw [integral_congr_ae e,site_law n d fun T u => (Lty T:ℝ)/(Lty (T.take (d+1))*Lty u),← sum_len (n+d),
    sum_KS_add]
  refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun y hy => ?_
  have s : (0:ℝ) < Lty t := Nat.cast_pos.2 (Lty_pos t (by rintro rfl; have := mem_KS.1 ht; simp at this))
  have c : ∑ u ∈ KS n, (ct val (Wty t) y u:ℝ) = Lty t := by exact_mod_cast ct_sum (mem_LS.1 hy) (Wty t)
  have k : (t++y).take (d+1) = t := by rw [← mem_KS.1 ht,List.take_left]
  rw [k]
  calc _ = ∑ u ∈ KS n, (ct val (Wty t) y u:ℝ)*(Lty (t++y)/(2*3^(n+d))/Lty t) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have : (0:ℝ) < Lty u := Nat.cast_pos.2 (Lty_pos u (by rintro rfl; have := mem_KS.1 hu; simp at this))
        field_simp
    _ = _ := by rw [← Finset.sum_mul,c]; field_simp

lemma exp_int (n d : ℕ) : Integrable (fun x => Real.exp (YY n d x)) nu :=
  not_not.1 fun h => by have := exp_YY n d; rw [integral_undef h] at this; norm_num at this

lemma markov {f : (ℤ → Bool) → ℝ} (h0 : ∀ x, 0 ≤ f x) (hi : Integrable f nu) {c a : ℝ} (hc : 0 < c)
    (h : ∫ x, f x ∂nu ≤ a) : nu.real {x | c ≤ f x} ≤ a/c := by
  rw [le_div_iff₀' hc]
  exact (mul_meas_ge_le_integral_of_nonneg (.of_forall h0) hi c).trans h

/-- Y ≥ −c except with probability (1+(ℓ_n−ng))/c. -/
theorem YY_low (n d : ℕ) {c : ℝ} (hc : 0 < c) : nu.real {x | YY n d x ≤ -c} ≤ (1+rem n)/c := by
  have p (x) : 0 ≤ Real.exp (YY n d x)-YY n d x := by linarith [Real.add_one_le_exp (YY n d x)]
  have m : ∫ x, (Real.exp (YY n d x)-YY n d x) ∂nu ≤ 1+rem n := by
    rw [integral_sub (exp_int n d) (YY_int n d),exp_YY]; linarith [YY_ge n d]
  have s : {x | YY n d x ≤ -c} ⊆ {x | c ≤ Real.exp (YY n d x)-YY n d x} := by
    intro x h
    have h : YY n d x ≤ -c := h
    change c ≤ _
    linarith [Real.exp_pos (YY n d x)]
  exact (measureReal_mono s (measure_ne_top _ _)).trans (markov p ((exp_int n d).sub (YY_int n d)) hc m)

/-- A sequence converging almost surely exceeds its limit with probability tending to 0. -/
lemma above {F : ℕ → (ℤ → Bool) → ℝ} (m : ∀ n, Measurable (F n)) {a b : ℝ} (h : a < b)
    (t : ∀ᵐ x ∂nu, Tendsto (fun n => F n x) atTop (𝓝 a)) :
    Tendsto (fun n => nu.real {x | b ≤ F n x}) atTop (𝓝 0) := by
  have c := tendstoInMeasure_iff_dist.1
    (tendstoInMeasure_of_tendsto_ae (fun n => (m n).aestronglyMeasurable) t) (b-a) (sub_pos.2 h)
  have c' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp c
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) c'
  refine measureReal_mono (fun x (k : b ≤ F n x) => ?_) (measure_ne_top _ _)
  change b-a ≤ dist (F n x) a
  rw [Real.dist_eq]; exact (sub_le_sub_right k a).trans (le_abs_self _)

/-- The exceptional event. -/
def Bd (γ : ℝ) (n d : ℕ) : Set (ℤ → Bool) :=
  {x | gam+γ ≤ Real.log (ln n x)/n} ∪ {x | bal*Real.log 2+γ ≤ Sr.ph n x/n} ∪
    {x | Real.exp (γ*n) ≤ GG n d x} ∪ {x | YY n d x ≤ -(γ*n)}

/-- Its probability tends to 0, uniformly in d. -/
theorem Bd_small {γ : ℝ} (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d, nu.real (Bd γ n d) < ε := by
  have a := above (fun n => (measurable_ln n).log.div_const (n:ℝ)) (lt_add_of_pos_right gam hγ) growth
  have b := above (fun n => (measurable_ph n).div_const (n:ℝ)) (lt_add_of_pos_right (bal*Real.log 2) hγ)
    Sr.corollary_R_a
  have c : Tendsto (fun n : ℕ => 1/Real.exp (γ*n)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)).inv_tendsto_atTop
  have e : Tendsto (fun n : ℕ => (1/(n:ℝ)+rem n/n)/γ) atTop (𝓝 ((0+0)/γ)) :=
    ((tendsto_const_div_atTop_nhds_zero_nat 1).add rem_small).div_const γ
  have s := ((a.add b).add c).add e
  have z : (0:ℝ)+0+0+(0+0)/γ < ε := by simpa using hε
  filter_upwards [s.eventually_lt_const z,eventually_gt_atTop 0] with n h n0 d
  have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
  refine lt_of_le_of_lt ?_ h
  refine (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add
    (measureReal_union_le _ _) (markov (GG_nonneg n d) (GG_int n d) (Real.exp_pos _) (GG_mean n d)))) ?_)
  refine (YY_low n d (mul_pos hγ n0')).trans (le_of_eq ?_)
  field_simp

/-- The bound of the integrand outside the exceptional event. -/
lemma good_low {γ : ℝ} {n : ℕ} (n0 : 0 < n) (d : ℕ) : ∀ᵐ x ∂nu, x ∉ Bd γ n d →
    Real.exp (-((bal*Real.log 2+Sr.dl+4*γ)*n)) ≤ (3/2)^n/ln n x*qs n d x := by
  have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
  filter_upwards [ae_Xs nu_mem,pp_split n d,fr_pos n] with x hx s f h
  simp only [Bd,mem_union,mem_ofPred_eq,not_or,not_le] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  rw [div_lt_iff₀ n0'] at h1 h2
  have a := ln_pos n hx
  have b := pp_pos n d hx
  have g : 0 < GG n d x := by rw [GG,← pp_PT n d hx]; exact div_pos f b
  have h3 := (Real.log_lt_iff_lt_exp g).2 h3
  have e : (3/2)^n/ln n x*qs n d x =
      Real.exp (n*Real.log (3/2)-Real.log (ln n x)-(-Real.log (pp n d x))+YY n d x) := by
    rw [q_eq n d hx,Real.exp_add,sub_neg_eq_add,Real.exp_add,Real.exp_log b,Real.exp_sub,Real.exp_log a,
      Real.exp_nat_mul,Real.exp_log (by norm_num)]; ring
  rw [e]
  refine Real.exp_le_exp.2 ?_
  rw [s,Sr.dl]; nlinarith

/-- Theorem 2 with all the error terms. -/
theorem two_main {γ : ℝ} (m d : ℕ) : 2^(m+1)*(Real.exp (-((bal*Real.log 2+Sr.dl+4*γ)*(m+1:ℕ)))*
    (1-Sr.eps m/Real.log 2-nu.real (Bd γ (m+1) d))) ≤ ZZ (m+1) d := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (Z_site m d)
  set c := Real.exp (-((bal*Real.log 2+Sr.dl+4*γ)*(m+1:ℕ)))
  have c0 : 0 < c := Real.exp_pos _
  have M : MeasurableSet (Bd γ (m+1) d) := by
    have p := (fm_two (m+1) d).measurable fun p => PT (m+1) d p.1 p.2
    have y : Measurable (YY (m+1) d) := ((measurable_ln _).log.sub
      ((measurable_ln d).comp (measurable_DD.iterate (m+1))).log).sub (measurable_ln _).log
    exact (((measurableSet_le measurable_const ((measurable_ln _).log.div_const _)).union
      (measurableSet_le measurable_const ((measurable_ph _).div_const _))).union
      (measurableSet_le measurable_const ((measurable_fr _).div p))).union
      (measurableSet_le y measurable_const)
  have i := int_two (η := nu) (m+1) d (bb d)
  have j : Integrable ((Bd γ (m+1) d).indicator fun _ => (1:ℝ)) nu := (integrable_const 1).indicator M
  have k : Integrable (fun x => bb d (kz (m+1+d) x) (kz (m+1) x)-(Bd γ (m+1) d).indicator (fun _ => (1:ℝ)) x) nu :=
    i.sub j
  have w : Integrable (fun x => (3/2)^(m+1)/ln (m+1) x*
      (qq d (kz (m+1+d) x) (kz (m+1) x)*bb d (kz (m+1+d) x) (kz (m+1) x))) nu := by
    refine (int_two (η := nu) (m+1) d fun T u => (3/2)^(m+1)/(Lty u:ℝ)*(qq d T u*bb d T u)).congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx; rw [ln_eq (m+1) hx]
  have t : c*(1-Sr.eps m/Real.log 2-nu.real (Bd γ (m+1) d)) ≤
      ∫ x, c*(bb d (kz (m+1+d) x) (kz (m+1) x)-(Bd γ (m+1) d).indicator (fun _ => (1:ℝ)) x) ∂nu := by
    rw [integral_const_mul,integral_sub i j,integral_indicator_const _ M,smul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (three_two m d) _) c0.le
  refine t.trans (integral_mono_ae (k.const_mul c) w ?_)
  filter_upwards [good_low (γ := γ) (Nat.succ_pos m) d,ae_Xs nu_mem] with x h hx
  have l := ln_pos (m+1) hx
  have q0 := qq_nonneg d (kz (m+1+d) x) (kz (m+1) x)
  have b0 := bb_nonneg d (kz (m+1+d) x) (kz (m+1) x)
  have b1 := bb_le d (kz (m+1+d) x) (kz (m+1) x)
  by_cases hb : x ∈ Bd γ (m+1) d
  · rw [indicator_of_mem hb]
    exact (mul_nonpos_of_nonneg_of_nonpos c0.le (by linarith)).trans (by positivity)
  · rw [indicator_of_notMem hb,sub_zero,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h hb) b0

/-- **Theorem 2**: if 𝔟 < 1 then Z(n,d) ≥ 2^{(1−𝔟−D−o(1))n}, uniformly in d ≥ 0. -/
theorem theorem_two (h : bal < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ d, (2:ℝ)^((1-bal-D-η)*(n:ℝ)) ≤ ZZ n d := by
  have l := Real.log_pos one_lt_two
  set γ := η*Real.log 2/5 with hγ
  have γ0 : 0 < γ := by positivity
  set c := (1-bal)/3 with hc
  have c0 : 0 < c := by rw [hc]; linarith
  have t1 : Tendsto (fun m => Sr.eps m/Real.log 2) atTop (𝓝 bal) := by
    have := Sr.eps_tendsto.div_const (Real.log 2)
    rwa [mul_div_cancel_right₀ _ l.ne'] at this
  have t2 : Tendsto (fun m : ℕ => Real.exp (-(γ*(m+1:ℕ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop γ0)
  have key : ∀ᶠ m : ℕ in atTop, ∀ d, (2:ℝ)^((1-bal-D-η)*((m+1:ℕ):ℝ)) ≤ ZZ (m+1) d := by
    filter_upwards [t1.eventually_lt_const (show bal < bal+c by linarith),
      (tendsto_add_atTop_nat 1).eventually (Bd_small γ0 c0),t2.eventually_lt_const c0] with m a b e d
    refine le_trans ?_ (two_main (γ := γ) m d)
    have f : Real.exp (-(γ*(m+1:ℕ))) ≤ 1-Sr.eps m/Real.log 2-nu.real (Bd γ (m+1) d) := by
      have := b d; linarith
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f
      (Real.exp_pos _).le) (by positivity))
    have k : Sr.dl = D*Real.log 2 := (div_mul_cancel₀ _ l.ne').symm
    have g : (2:ℝ)^(m+1) = Real.exp ((m+1:ℕ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log two_pos]
    rw [g,← Real.exp_add,← Real.exp_add,Real.rpow_def_of_pos two_pos,k,hγ]
    congr 1; ring
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually key,eventually_ge_atTop 1] with n a b
  rwa [Nat.sub_add_cancel b] at a

/-- If ν is not ergodic, Z(n,d) > 2^{0.598n} for all large n and all d. -/
theorem two_not (h : ¬ Ergodic (zsh 1) nu) :
    ∀ᶠ n : ℕ in atTop, ∀ d, (2:ℝ)^(0.598*(n:ℝ)) < ZZ n d := by
  have a := theorem_b h
  have b : D < 1.76/10^4 := D_hand
  filter_upwards [theorem_two (h := by linarith) (η := 1/10^4) (by norm_num),eventually_gt_atTop 0] with n c n0 d
  refine lt_of_lt_of_le ((Real.rpow_lt_rpow_left_iff one_lt_two).2 ?_) (c d)
  have n0' : (0:ℝ) < n := Nat.cast_pos.2 n0
  refine mul_lt_mul_of_pos_right ?_ n0'
  norm_num at a b ⊢; linarith

/-- **Theorem 2, the criterion**: Z(n,d) ≤ 2^{0.598n} for infinitely many n, each with some d, makes ν
ergodic. -/
theorem two_a (h : ∃ᶠ n : ℕ in atTop, ∃ d, ZZ n d ≤ (2:ℝ)^(0.598*(n:ℝ))) : Ergodic (zsh 1) nu := by
  by_contra q
  obtain ⟨n,⟨d,a⟩,b⟩ := (h.and_eventually (two_not q)).exists
  exact (b d).not_ge a

end Kol.Es
#print axioms Kol.Es.theorem_two
#print axioms Kol.Es.two_a
