import MtThmA

/-!
# structure/matched-counts: Theorems A–D for the Haar law of the group G, and the size remarks
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
open Kol.Dk (Sw Sw_congr Sw_mono Sw_mul Sw_nonneg rt MM MM_pos one_le_W)
open DZ.Ray (R)
open DZ.Ray (lamP)
open scoped Kol.Ca

variable {t : ℝ}

/-! ### The remark after Theorem A -/

/-- F(t) ≥ d + tγ₀ for t ≥ 0. -/
theorem Pr_ge_dd (h : 0 ≤ t) : dd+t*g0 ≤ Pr t := by
  obtain ⟨L,hL⟩ := exists_law' (fun v => ((la_rt none).pos v).le) (la_rt none).one (la_rt none).add
  have := hL.1
  have r := dd_la none hL
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε,hε,e1⟩ : ∃ ε, 0 < ε ∧ ε*(1+t) = η := ⟨η/(1+t),by positivity,by field_simp⟩
  let P : ℕ → List Bool → Prop := fun n v => Bd (ut none v) ε n ∧
    L (Cl v) ≤ ENNReal.ofReal (Real.exp (-(n*(dd-ε))))
  have ev : ∀ᵐ x ∂L, ∀ᶠ n in atTop, P n (ρ n x) := by
    filter_upwards [r] with x h1
    refine (band_a (to_Ea none h1) hε).and (rate_small (show dd-ε < dd by linarith) (h1.congr fun n => ?_))
    rw [measureReal_def,hL.2,ENNReal.toReal_ofReal ((la_rt none).pos _).le]
  have t1 : Tendsto (fun n => L {x | P n (ρ n x)}) atTop (𝓝 (L univ)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
      (fun n => measurableSet_setOfPred.2 (meas_pre' n (P n))) (ev.mono fun x h => h.mono fun n q => iff_of_true q trivial)
  rw [measure_univ] at t1
  have z : Tendsto (fun n : ℕ => Real.log (1/2)/(n:ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have lo := z.add_const (dd+t*g0-η)
  rw [zero_add] at lo
  suffices dd+t*g0-η ≤ Pr t by linarith
  refine le_of_tendsto_of_tendsto lo (two_d h none).1 ?_
  filter_upwards [t1.eventually (lt_mem_nhds (show ENNReal.ofReal (1/2) < 1 by
    rw [ENNReal.ofReal_lt_one]; norm_num)),eventually_gt_atTop 0] with n hn n0
  have hn' : (0:ℝ) < n := by exact_mod_cast n0
  have c := cyl_bad L n (P := P n)
    (K := fun v => Real.exp (-(n*(dd-ε))-n*(g0-ε)*t)*((ut none v).length:ℝ)^t)
    (fun v => by positivity) fun v _ h' => by
      refine h'.2.trans (ENNReal.ofReal_le_ofReal ?_)
      have := Real.rpow_le_rpow (Real.exp_pos _).le h'.1.1 h
      rw [← Real.exp_mul] at this
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
      rw [← Real.exp_add]; congr 1; ring
  rw [Sw_mul] at c
  have c := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (Sw_nonneg (fun v => by positivity) n))).1 (hn.le.trans c)
  have p : 0 < Sw n fun v => ((ut none v).length:ℝ)^t := by
    by_contra q
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(n*(dd-ε))-n*(g0-ε)*t)).le (not_lt.1 q)
    linarith
  have c := Real.log_le_log (by norm_num) c
  rw [Real.log_mul (Real.exp_pos _).ne' p.ne',Real.log_exp] at c
  rw [le_div_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',← e1]
  linarith

/-- γ₀ = F′(1) if F is differentiable at 1. -/
theorem g0_eq {α : ℝ} (hd : HasDerivAt Pr α 1) : α = g0 := by
  have m : IsLocalMin (fun t => Pr t-(dd+t*g0)) 1 := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht
    have := Pr_ge_dd ht.le
    rw [Pr_one,g0]; rw [g0] at this; linarith
  have := m.hasDerivAt_eq_zero (hd.sub (((hasDerivAt_id (1:ℝ)).mul_const g0).const_add dd))
  linarith

/-- So Theorem C at t = 1 has the exponent of Theorem A(b). -/
theorem C_one {α : ℝ} (hd : HasDerivAt Pr α 1) : 2*(Pr 1-1*α)-Real.log 2 = 2*dd-Real.log 2 := by
  rw [g0_eq hd,Pr_one,g0]; ring

/-! ### How large is all this? -/

lemma lamP_p : 0 < lamP := by linarith [DZ.Ray.rate_bounds.2.2.1]

/-- The slopes of F are at most log λ₊. -/
lemma Pr_slope {s : ℝ} (h : 0 ≤ s) (hst : s ≤ t) : Pr t ≤ Pr s+(t-s)*Real.log lamP := by
  have p0 := lamP_p
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hl : lamP < lamP*Real.exp (η/(1+(t-s))) :=
    lt_mul_of_one_lt_right p0 (Real.one_lt_exp_iff.2 (div_pos hη (by linarith)))
  refine le_of_tendsto_of_tendsto (tendsto_Pr (h.trans hst)) ((tendsto_Pr h).add_const ((t-s)*Real.log lamP+η)) ?_
    |>.trans (le_of_eq (by ring))
  filter_upwards [DZ.Ray.ev_lp hl,eventually_gt_atTop 0] with n h1 n0
  have hn' : (0:ℝ) < n := by exact_mod_cast n0
  have b : MM n t ≤ ((lamP*Real.exp (η/(1+(t-s))))^n)^(t-s)*MM n s := by
    rw [MM,MM,← Sw_mul]
    refine Sw_mono n fun v hv => ?_
    have a1 := one_le_W v
    rw [show t = (t-s)+s by ring,Real.rpow_add (by linarith),show t-s+s-s = t-s by ring]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) (le_trans ?_ h1) (by linarith)) (by positivity)
    subst hv; exact_mod_cast DZ.Ray.le_lp v
  have b := Real.log_le_log (MM_pos (h.trans hst) n) b
  rw [Real.log_mul (by positivity) (MM_pos h n).ne',Real.log_rpow (by positivity),Real.log_pow,
    Real.log_mul p0.ne' (Real.exp_pos _).ne',Real.log_exp] at b
  have w : (t-s)*(η/(1+(t-s))) ≤ η := by
    rw [mul_div_assoc',div_le_iff₀ (by linarith)]; nlinarith
  rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne']
  nlinarith [mul_le_mul_of_nonneg_left w hn'.le]

lemma log_lam : Real.log (lamP/(3/2)) = Real.log lamP-Real.log 3+Real.log 2 := by
  rw [Real.log_div lamP_p.ne' (by norm_num),Real.log_div (by norm_num) (by norm_num)]; ring

lemma lam_nonneg : 0 ≤ Real.log (lamP/(3/2)) :=
  Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith [DZ.Ray.rate_bounds.2.2.1])

/-- |F(t) − log 2 − t log(3/2)| ≤ |t − 1| log(λ₊/(3/2)) for t ≥ 0. -/
theorem Pr_near_line (h : 0 ≤ t) :
    |Pr t-Real.log 2-t*Real.log (3/2)| ≤ |t-1| * Real.log (lamP/(3/2)) := by
  have l3 : Real.log (3/2) = Real.log 3-Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  rcases le_total 1 t with h1 | h1
  · have a := Pr_low h1
    have b := Pr_slope zero_le_one h1
    rw [Pr_one] at b
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),log_lam,l3]
    linarith
  · have a := Pr_convex.2 (show (0:ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl) (show (1:ℝ) ∈ Ici 0 from mem_Ici.2 zero_le_one)
      (sub_nonneg.2 h1) h (by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,mul_one] at a
    rw [Pr_zero,Pr_one] at a
    have b := Pr_slope h h1
    rw [Pr_one] at b
    rw [abs_of_nonpos (by rw [l3]; linarith),abs_of_nonpos (by linarith),log_lam,l3]
    linarith

/-- F(t) − tF′₊(t) ≥ log 2 − t log(2λ₊/3) for t ≥ 1. -/
theorem intercept_ge (h : 1 ≤ t) : Real.log 2-t*Real.log (lamP/(3/2)) ≤ Pr t-t*Rd t := by
  have a := rd_slope (by linarith : 0 < t) (lt_add_one t)
  have b := Pr_slope (by linarith : 0 ≤ t) (lt_add_one t).le
  rw [slope_def_field,add_sub_cancel_left,div_one] at a
  rw [add_sub_cancel_left,one_mul] at b
  have c := Pr_low h
  have l3 : Real.log (3/2) = Real.log 3-Real.log 2 := Real.log_div (by norm_num) (by norm_num)
  have := mul_le_mul_of_nonneg_left (a.trans (show _ ≤ Real.log lamP by linarith)) (by linarith : 0 ≤ t)
  rw [log_lam]; rw [l3] at c
  linarith

/-- t_* > 6400 as soon as λ₊ ≤ 1.50008. -/
theorem tst_big (hl : lamP ≤ 1.50008) : ((6400:ℝ):EReal) < tst := by
  have l2 := Real.log_two_gt_d9
  have a : Real.log (lamP/(3/2)) ≤ 1.50008/(3/2)-1 := by
    refine (Real.log_le_sub_one_of_pos (div_pos lamP_p (by norm_num))).trans ?_
    gcongr
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (show (6400:ℝ) < 6450 by norm_num)) (le_sSup ⟨6450,⟨by norm_num,?_⟩,rfl⟩)
  have := intercept_ge (show (1:ℝ) ≤ 6450 by norm_num)
  norm_num at a l2 ⊢
  linarith

/-- If λ₊ = 3/2 then F is linear and t_* = ∞. -/
theorem flat (hl : lamP = 3/2) : (∀ t, 0 ≤ t → Pr t = Real.log 2+t*Real.log (3/2)) ∧ tst = ⊤ := by
  have z : Real.log (lamP/(3/2)) = 0 := by rw [hl,div_self (by norm_num),Real.log_one]
  constructor
  · intro t h
    have := Pr_near_line h
    rw [z,mul_zero] at this
    have := abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
    linarith
  · refine EReal.eq_top_iff_forall_lt _ |>.2 fun y => ?_
    refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (show y < max 1 (y+1) from (lt_add_one y).trans_le (le_max_right _ _)))
      (le_sSup ⟨max 1 (y+1),⟨le_max_left _ _,?_⟩,rfl⟩)
    have := intercept_ge (le_max_left 1 (y+1))
    rw [z,mul_zero,sub_zero] at this
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-! ### The theorems for the Haar law of G -/

/-- The action of g ∈ G on infinite strings. -/
def gy (g : Gc) (x : R) : R := ay (sg g) x
lemma pre_gy (g : Gc) (x : R) (n : ℕ) : ρ n (gy g x) = gv g (ρ n x) := by rw [gy,pre_ay,gv_ap]

/-- R(g) of Theorem A. -/
noncomputable def RR (a b : Option Bool) (g : Gc) : ℝ := Ql (la a) (la b) (sg g) []
/-- N_n(g,ε) of Theorem A. -/
noncomputable def NA (g : Gc) (a b : Option Bool) (ε : ℝ) (n : ℕ) : ℕ :=
  {v : List Bool | v.length = n ∧
    (Real.exp (n*(g0-ε)) ≤ (ut a v).length ∧ ((ut a v).length:ℝ) ≤ Real.exp (n*(g0+ε))) ∧
    (Real.exp (n*(g0-ε)) ≤ (ut b (gv g v)).length ∧ ((ut b (gv g v)).length:ℝ) ≤ Real.exp (n*(g0+ε)))}.ncard

variable (μ : Measure Gc) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

/-- **Theorem A.** -/
theorem theorem_A : ∀ᵐ g ∂μ, ∀ a b : Option Bool,
    (0 < RR a b g ∧ Tendsto (fun n : ℕ => (2/9)^n*Sw n fun v => ((ut a v).length:ℝ)*(ut b (gv g v)).length) atTop
      (𝓝 (4/9*(hh (rt a)*hh (rt b))*RR a b g))) ∧
    (Tendsto (fun ε => liminf (fun n : ℕ => Real.log (NA g a b ε n)/n) atTop) (𝓝[>] 0) (𝓝 (2*dd-Real.log 2)) ∧
     Tendsto (fun ε => limsup (fun n : ℕ => Real.log (NA g a b ε n)/n) atTop) (𝓝[>] 0) (𝓝 (2*dd-Real.log 2)) ∧
     0 < 2*dd-Real.log 2) ∧
    (hdim (Ea a) = ENNReal.ofReal (dd/Real.log 2) ∧
     hdim (Ea a ∩ gy g ⁻¹' Ea b) = ENNReal.ofReal ((2*dd-Real.log 2)/Real.log 2)) := by
  filter_upwards [ae_Ga (haar_sgn μ)] with g h a b
  refine ⟨⟨(h a b).gd.1 [],?_⟩,?_,dim_Ea a,(h a b).c⟩
  · simp only [gv_ap]; exact A_a (h a b).lim
  · have := (h a b).b
    have e (ε : ℝ) (n : ℕ) : NA g a b ε n = Nb (sg g) a b ε n := by simp only [NA,gv_ap]; rfl
    simp only [e]
    exact ⟨this.1,this.2,dd_pos.2⟩

/-- **Theorem A(a)**: the mean, all moments, and convergence in L^p. -/
theorem theorem_A_moments (a b : Option Bool) :
    ∫ g, RR a b g ∂μ = 1 ∧ (∀ p : ℝ, Integrable (fun g => (RR a b g)^p) μ) ∧
    ∀ p : ℝ, 1 ≤ p → Tendsto (fun n : ℕ => ∫ g, |(2/9)^n*(Sw n fun v => ((ut a v).length:ℝ)*(ut b (gv g v)).length)-
      4/9*(hh (rt a)*hh (rt b))*RR a b g|^p ∂μ) atTop (𝓝 0) := by
  have q1 : (5/9:ℝ) < 2/3 := by norm_num
  have q2 : (1/2:ℝ) ≤ 5/9 := by norm_num
  refine ⟨five_mean (haar_sgn μ) q1 q2 (la_rt a) (la_rt b),
    fun p => five_moments (haar_sgn μ) q1 q2 (la_rt a) (la_rt b) p,fun p hp => ?_⟩
  simp only [gv_ap]; exact A_Lp (haar_sgn μ) a b hp

/-- **Theorem B.** -/
theorem theorem_B : (∀ᵐ g ∂μ, ∀ (a b : Option Bool) (s t : ℝ), 0 ≤ s → 0 ≤ t → (s:EReal) < tst → (t:EReal) < tst →
    Tendsto (fun n : ℕ => Real.log (Sw n fun v => (hh (ut a v))^s*(hh (ut b (gv g v)))^t)/n) atTop
      (𝓝 (Pr s+Pr t-Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (Sw n fun v => ((ut a v).length:ℝ)^s*((ut b (gv g v)).length:ℝ)^t)/n) atTop
      (𝓝 (Pr s+Pr t-Real.log 2))) ∧ ((Real.log 2/(2*Real.log (10/9)) : ℝ):EReal) ≤ tst := by
  refine ⟨?_,tst_ge⟩
  filter_upwards [ae_Gg (haar_sgn μ)] with g h a b s t hs ht hs' ht'
  simp only [gv_ap]; exact h.B a b hs ht hs' ht'

/-- N_n^α(g,ε) of Theorem C. -/
noncomputable def NC (g : Gc) (a b : Option Bool) (α ε : ℝ) (n : ℕ) : ℕ :=
  {v : List Bool | v.length = n ∧ |Real.log (hh (ut a v))/n-α| ≤ ε ∧ |Real.log (hh (ut b (gv g v)))/n-α| ≤ ε}.ncard

/-- **Theorem C.** -/
theorem theorem_C : ∀ᵐ g ∂μ, ∀ (a b : Option Bool) (t α : ℝ), 0 < t → (t:EReal) < tst → HasDerivAt Pr α t →
    Tendsto (fun ε => liminf (fun n : ℕ => Real.log (NC g a b α ε n)/n) atTop) (𝓝[>] 0)
      (𝓝 (2*(Pr t-t*α)-Real.log 2)) ∧
    Tendsto (fun ε => limsup (fun n : ℕ => Real.log (NC g a b α ε n)/n) atTop) (𝓝[>] 0)
      (𝓝 (2*(Pr t-t*α)-Real.log 2)) ∧ 0 < 2*(Pr t-t*α)-Real.log 2 := by
  filter_upwards [ae_Gg (haar_sgn μ)] with g h a b t α ht ht' hd
  have e (ε : ℝ) (n : ℕ) : NC g a b α ε n = Na (sg g) a b α ε n := by simp only [NC,gv_ap]; rfl
  simp only [e]
  exact h.C a b ht ht' hd

/-- X_n(t) of Theorem D. -/
noncomputable def XD (g : Gc) (a b : Option Bool) (t : ℝ) (n : ℕ) : ℝ :=
  Real.log (Sw n fun v => (hh (ut a v)*hh (ut b (gv g v)))^t)/n

/-- **Theorem D.** -/
theorem theorem_D {T : ℝ} (hT : tst = (T:EReal)) : (∀ᵐ g ∂μ, ∀ (a b : Option Bool) (t : ℝ), T ≤ t →
    GG' T+(t-T)*derivWithin GG' (Iio T) T ≤ liminf (XD g a b t) atTop ∧
    liminf (XD g a b t) atTop ≤ limsup (XD g a b t) atTop ∧
    limsup (XD g a b t) atTop ≤ min (GG' t) (t*GG' T/T) ∧
    (DifferentiableAt ℝ Pr T → Tendsto (XD g a b t) atTop (𝓝 (t*GG' T/T)))) ∧
    ∀ t, T < t → Pr t-t*Ld t < 1/2*Real.log 2 → t*GG' T/T < GG' t := by
  refine ⟨?_,fun t h h' => D_less hT h h'⟩
  filter_upwards [ae_Gg (haar_sgn μ)] with g h a b t ht
  have e : XD g a b t = Xn (sg g) a b t := by funext n; simp only [XD,gv_ap]; rfl
  rw [e]
  have d := h.D a b hT ht
  exact ⟨d.1,d.2.1,d.2.2,fun hd => h.D_freeze a b hT hd ht⟩

#print axioms Pr_ge_dd
#print axioms tst_big
#print axioms flat
#print axioms theorem_A
#print axioms theorem_A_moments
#print axioms theorem_B
#print axioms theorem_C
#print axioms theorem_D
end Kol.Mt
