import KcShare

/-! `results/measures/keane-criteria`, Proposition 10 (mirror pairs): `T^R_m = lim_n T^R_{m,n}`
increases in `m` to the mass of the components that are not equal to their mirror image, which is
0 or 1; and the ergodicity criterion (2.5). -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.DZ.Ray Set MeasureTheory Filter Topology ENNReal
variable {x : ℤ → Bool} {ξ η : Measure (ℤ → Bool)} {m : ℕ} {w : List Bool} {c : ℝ}

/-- Frequencies do not change under the shift. -/
lemma Fq_shift : Fq w (zsh 1 x) c ↔ Fq w x c := by
  have h := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' (𝕜 := ℝ)
    (g := (cy w).indicator fun _ => (1:ℝ)) (by
      refine (Metric.isBounded_Icc (0:ℝ) 1).subset ?_
      rintro _ ⟨x,rfl⟩
      by_cases q : x ∈ cy w <;> simp [q]) (zsh 1) x
  simp only [fq_birk] at h
  constructor
  · intro a
    have := Tendsto.sub a h
    rw [sub_zero] at this
    exact this.congr fun n => by ring
  · intro a
    have := Tendsto.add a h
    rw [add_zero] at this
    exact this.congr fun n => by ring

lemma meas_Fq (w : List Bool) (c : ℝ) : MeasurableSet {x | Fq w x c} := by
  refine measurableSet_tendsto (𝓝 c) fun n => ?_
  simp only [count_eq]
  refine Measurable.div_const (Finset.measurable_fun_sum (Finset.range n) fun (i : ℕ) _ => ?_) _
  exact ((measurable_const (a := (1:ℝ))).indicator (meas_cy w)).comp (measurable_zsh i)

/-- Two different good laws are separated by an invariant set. -/
lemma separate (hξ : Gd ξ) (hη : Gd η) (h : ξ ≠ η) : ∃ A, FG.Inv A ∧ ξ Aᶜ = 0 ∧ η A = 0 := by
  obtain ⟨w,hw⟩ : ∃ w, ξ.real (cy w) ≠ η.real (cy w) := by
    by_contra q; push Not at q; exact h (cy_ext hξ.1 hη.1 q)
  refine ⟨{x | Fq w x (ξ.real (cy w))},.mk' (meas_Fq w _) fun x => Fq_shift,?_,?_⟩
  · filter_upwards [fq_erg hξ] with x hx using hx w
  · rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [fq_erg hη] with x hx q
    exact hw (tendsto_nhds_unique q (hx w))

lemma mean_MX (hξ : ξ ∈ MX) (hη : η ∈ MX) : (2⁻¹ : ℝ≥0∞) • (ξ+η) ∈ MX := by
  have := MX.prob hξ
  have := MX.prob hη
  refine ⟨⟨?_⟩,⟨measurable_zsh 1,?_⟩,?_⟩
  · rw [smul_apply,add_apply,measure_univ,measure_univ,smul_eq_mul,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · rw [Measure.map_smul,Measure.map_add _ _ (measurable_zsh 1),hξ.2.1.map_eq,hη.2.1.map_eq]
    exact (measurable_zsh 1).aemeasurable
  · rw [smul_apply,add_apply,hξ.2.2,hη.2.2]; simp

/-- The laws of the types at depth `m` of two different good laws become singular. -/
theorem types_singular (hξ : Gd ξ) (hη : Gd η) (h : ξ ≠ η) :
    Tendsto (fun m => (∑ v ∈ KS m, |ξ.real {x | kz m x = v}-η.real {x | kz m x = v}|)/2) atTop
      (𝓝 1) := by
  have := MX.prob hξ.1
  have := MX.prob hη.1
  obtain ⟨A,iA,a,b⟩ := separate hξ hη h
  have k := key_approx (mean_MX hξ.1 hη.1) iA
  have := (k.const_mul 2).const_sub 1
  rw [mul_zero,sub_zero] at this
  refine this.congr fun m => ?_
  have r (E : Set (ℤ → Bool)) : ((2⁻¹ : ℝ≥0∞) • (ξ+η)).real E = (ξ.real E+η.real E)/2 := by
    rw [measureReal_ennreal_smul_apply,measureReal_add_apply]; simp; ring
  have z1 (E : Set (ℤ → Bool)) : ξ.real (A ∩ E) = ξ.real E := by
    rw [measureReal_def,measureReal_def]; congr 1
    refine le_antisymm (measure_mono inter_subset_right) ?_
    calc ξ E ≤ ξ ((A ∩ E) ∪ Aᶜ) := measure_mono fun x hx => by
          by_cases q : x ∈ A
          · exact .inl ⟨q,hx⟩
          · exact .inr q
      _ ≤ _ := (measure_union_le _ _).trans (by rw [a,add_zero])
  have z2 (E : Set (ℤ → Bool)) : ξ.real (Aᶜ ∩ E) = 0 := by
    rw [measureReal_def,measure_mono_null inter_subset_left a]; rfl
  have z3 (E : Set (ℤ → Bool)) : η.real (A ∩ E) = 0 := by
    rw [measureReal_def,measure_mono_null inter_subset_left b]; rfl
  have z4 (E : Set (ℤ → Bool)) : η.real (Aᶜ ∩ E) = η.real E := by
    rw [measureReal_def,measureReal_def]; congr 1
    refine le_antisymm (measure_mono inter_subset_right) ?_
    calc η E ≤ η ((Aᶜ ∩ E) ∪ A) := measure_mono fun x hx => by
          by_cases q : x ∈ A
          · exact .inr q
          · exact .inl ⟨q,hx⟩
      _ ≤ _ := (measure_union_le _ _).trans (by rw [b,add_zero])
  have s1 := (Sr.fm_kz m).sum_mass (μ := ξ) (kz_mem_KS m) univ
  have s2 := (Sr.fm_kz m).sum_mass (μ := η) (kz_mem_KS m) univ
  simp only [univ_inter,probReal_univ] at s1 s2
  have t (v : List Bool) : |ξ.real {x | kz m x = v}-η.real {x | kz m x = v}| =
      ξ.real {x | kz m x = v}+η.real {x | kz m x = v}
        -4*min ((ξ.real {x | kz m x = v}+0)/2) ((0+η.real {x | kz m x = v})/2) := by
    rcases le_total (ξ.real {x | kz m x = v}) (η.real {x | kz m x = v}) with q | q
    · rw [abs_of_nonpos (by linarith),min_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith),min_eq_right (by linarith)]; ring
  simp only [kerr,r,z1,z2,z3,z4,t]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,s1,s2,← Finset.mul_sum]; ring

/-- The distance `mg m ξ` for a component: 0 for a reversible one, with limit 1 otherwise. -/
theorem mg_zero (hξ : ξ ∈ MX) (h : ξ.map rf = ξ) (m : ℕ) : mg m ξ = 0 := by
  have (v : List Bool) : ξ.real {x | kz m x = mi v} = ξ.real {x | kz m x = v} := by
    rw [← kz_map_rf hξ,h]
  simp [mg,this]

theorem mg_one (hξ : Gd ξ) (h : ξ.map rf ≠ ξ) : Tendsto (fun m => mg m ξ) atTop (𝓝 1) := by
  refine (types_singular hξ (rf_gd hξ) h.symm).congr fun m => ?_
  simp only [mg,kz_map_rf hξ.1]

lemma mg_bd (hξ : ξ ∈ MX) (m : ℕ) : 0 ≤ mg m ξ ∧ mg m ξ ≤ 1 := by
  have := MX.prob hξ
  have := MX.prob (rf_MX hξ)
  refine ⟨by unfold mg; positivity,?_⟩
  have s1 := (Sr.fm_kz m).sum_mass (μ := ξ) (kz_mem_KS m) univ
  have s2 := (Sr.fm_kz m).sum_mass (μ := ξ.map rf) (kz_mem_KS m) univ
  simp only [univ_inter,probReal_univ,kz_map_rf hξ] at s1 s2
  have : ∑ v ∈ KS m, |ξ.real {x | kz m x = v}-ξ.real {x | kz m x = mi v}| ≤
      ∑ v ∈ KS m, (ξ.real {x | kz m x = v}+ξ.real {x | kz m x = mi v}) :=
    Finset.sum_le_sum fun v _ => (abs_sub _ _).trans (by
      rw [abs_of_nonneg measureReal_nonneg,abs_of_nonneg measureReal_nonneg])
  rw [Finset.sum_add_distrib,s1,s2] at this
  unfold mg; linarith

/-- `T^R_m`, the limit of `T^R_{m,n}` in `n`. -/
noncomputable def TRl (m : ℕ) : ℝ := ∫ ω, mg m (Kp ω) ∂nu

lemma TRl_le {m n : ℕ} (h : m ≤ n) : TRl m ≤ TR m n := by
  refine le_of_tendsto (TR_limit m) ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (TR_anti (h.trans hk)).trans ih

theorem TRl_mono : Monotone TRl := by
  refine monotone_nat_of_le_succ fun m => ?_
  refine le_of_tendsto_of_tendsto (TR_limit m) (TR_limit (m+1)) ?_
  filter_upwards [eventually_ge_atTop (m+1)] with n hn using TR_mono hn

lemma meas_mg (m : ℕ) : Measurable fun ω => mg m (Kp ω) := by
  unfold mg
  exact (Finset.measurable_fun_sum _ fun v _ => ((measurable_kp_real (measurableSet_kz_eq m v)).sub
    (measurable_kp_real (measurableSet_kz_eq m (mi v)))).abs).div_const 2

/-- The mass of the components different from their mirror image. -/
noncomputable def irr : ℝ := nu.real {ω | (Kp ω).map rf ≠ Kp ω}

theorem irr_zero_one : (irr = 0 ∧ ∀ᵐ ω ∂nu, (Kp ω).map rf = Kp ω) ∨
    (irr = 1 ∧ ∀ᵐ ω ∂nu, (Kp ω).map rf ≠ Kp ω) := by
  rcases rev_zero_one with h | h
  · refine .inr ⟨?_,h⟩
    have : nu {ω | (Kp ω).map rf ≠ Kp ω} = nu univ :=
      measure_congr (by filter_upwards [h] with ω h using iff_of_true h trivial)
    rw [irr,measureReal_def,this,measure_univ]; rfl
  · refine .inl ⟨?_,h⟩
    rw [irr,measureReal_def,measure_eq_zero_iff_ae_notMem.2 (by
      filter_upwards [h] with ω h using not_not.2 h)]; rfl

/-- `T^R_m` tends to the mass of the irreversible components. -/
theorem TRl_limit : Tendsto TRl atTop (𝓝 irr) := by
  rcases irr_zero_one with ⟨e,h⟩ | ⟨e,h⟩
  · have (m : ℕ) : TRl m = 0 := by
      rw [TRl,show (0:ℝ) = ∫ _, (0:ℝ) ∂nu by simp]
      refine integral_congr_ae ?_
      filter_upwards [h,kp_good] with ω h g using mg_zero g.1 h m
    rw [e]; exact tendsto_const_nhds.congr fun m => (this m).symm
  · rw [e,show (1:ℝ) = ∫ _, (1:ℝ) ∂nu by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun m => (meas_mg m).aestronglyMeasurable) (integrable_const _) (fun m => ?_) ?_
    · filter_upwards [kp_good] with ω g
      obtain ⟨a,b⟩ := mg_bd g.1 m
      rwa [Real.norm_eq_abs,abs_of_nonneg a]
    · filter_upwards [h,kp_good] with ω h g using mg_one g h

lemma TRl_nonneg (m : ℕ) : 0 ≤ TRl m := integral_nonneg_of_ae (by
  filter_upwards [kp_good] with ω g using (mg_bd g.1 m).1)

lemma TRl_inf (m : ℕ) : (⨅ d, TR m (m+d)) = TRl m := by
  refine tendsto_nhds_unique (tendsto_atTop_ciInf (antitone_nat_of_succ_le fun d =>
    TR_anti (Nat.le_add_right m d)) ⟨0,by rintro _ ⟨d,rfl⟩; exact TR_nonneg m _⟩) ?_
  exact ((TR_limit m).comp (tendsto_add_atTop_nat m)).congr fun d => by
    rw [Function.comp_apply,add_comm]

lemma TRl_le_irr (m : ℕ) : TRl m ≤ irr := TRl_mono.ge_of_tendsto TRl_limit m

/-- **Proposition 10.** The mirror statistic is monotone in both variables, has a limit in `n`, and
the limits increase to the mass of the components different from their mirror image, 0 or 1. -/
theorem proposition10 :
    (∀ m n, m ≤ n → TR m (n+1) ≤ TR m n) ∧ (∀ m n, m+1 ≤ n → TR m n ≤ TR (m+1) n) ∧
    (∀ m, Tendsto (fun n => TR m n) atTop (𝓝 (TRl m))) ∧ Monotone TRl ∧
    Tendsto TRl atTop (𝓝 (nu.real {ω | (Kp ω).map rf ≠ Kp ω})) ∧
    (nu.real {ω | (Kp ω).map rf ≠ Kp ω} = 0 ∨ nu.real {ω | (Kp ω).map rf ≠ Kp ω} = 1) :=
  ⟨fun _ _ => TR_anti,fun _ _ => TR_mono,TR_limit,TRl_mono,TRl_limit,
    irr_zero_one.imp And.left And.left⟩

/-- **(2.5).** -/
theorem two_five : Ergodic (zsh 1) nu ↔ (⨆ m, ⨅ d, TR m (m+d)) < 1 := by
  have s : (⨆ m, ⨅ d, TR m (m+d)) = irr := by
    simp only [TRl_inf]
    exact tendsto_nhds_unique (tendsto_atTop_ciSup TRl_mono
      ⟨irr,by rintro _ ⟨m,rfl⟩; exact TRl_le_irr m⟩) TRl_limit
  rw [s,corollary7]
  rcases irr_zero_one with ⟨e,h⟩ | ⟨e,h⟩
  · rw [e]
    refine iff_of_true (fun q => ?_) one_pos
    obtain ⟨ω,a,b⟩ := (h.and q).exists
    exact b a
  · rw [e]; exact iff_of_false (fun q => q h) (lt_irrefl _)

/-- Any bound below 1 for every `m` at one place `n` is enough. -/
theorem ergodic_of_mirror {c : ℝ} (hc : c < 1) (h : ∀ m, ∃ n, m ≤ n ∧ TR m n ≤ c) :
    Ergodic (zsh 1) nu := by
  refine two_five.2 (lt_of_le_of_lt (ciSup_le fun m => ?_) hc)
  obtain ⟨n,a,b⟩ := h m
  rw [TRl_inf]; exact (TRl_le a).trans b

end Kol.Kc
