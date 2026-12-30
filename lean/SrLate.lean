import SrCount

/-! short-returns, Theorem R(c): (5.12) and the lower bounds for the next copy. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
variable {x y : ℤ → Bool} {η : Law}

lemma measurable_sd (σ : ℤ) (h : ℕ) : Measurable (sd σ h) := by
  unfold sd
  split_ifs
  · exact measurable_th h
  · exact measurable_const.sub (measurable_tl h)

/-- Site 0 is uniform in its cell: it is seldom near the end. -/
lemma near_end (σ : ℤ) (h : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    nu.real {x | (sd σ h x:ℝ) ≤ 2*δ*ln h x} ≤ 2*δ := by
  classical
  have mE : MeasurableSet {x | (sd σ h x:ℝ) ≤ 2*δ*ln h x} :=
    measurableSet_le (measurable_from_top.comp (measurable_sd σ h)) ((measurable_ln h).const_mul _)
  have mi : Measurable ({x | (sd σ h x:ℝ) ≤ 2*δ*ln h x}.indicator fun _ => (1:ℝ)) := measurable_const.indicator mE
  have b : ∀ x ∈ Xs, |{x | (sd σ h x:ℝ) ≤ 2*δ*ln h x}.indicator (fun _ => (1:ℝ)) x| ≤ 1 := fun x _ => by
    unfold indicator; split_ifs <;> simp
  have e : nu.real {x | (sd σ h x:ℝ) ≤ 2*δ*ln h x} =
      ∫ x, {x | (sd σ h x:ℝ) ≤ 2*δ*ln h x}.indicator (fun _ => (1:ℝ)) x ∂nu := by
    rw [integral_indicator_const _ mE,smul_eq_mul,mul_one]
  rw [e,← avg_mean nu_mem h mi b]
  refine (integral_mono_ae (avg_int nu_mem h mi b) (integrable_const (2*δ)) ?_).trans
    (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [ae_Xs nu_mem] with x hx
  have L := ln_pos h hx
  have t := tl_nonpos_th_pos h hx
  unfold tileAvg
  rw [div_le_iff₀ L]
  have q : ∑ z ∈ Finset.Ico (tl h x) (th h x),
      {x | (sd σ h x:ℝ) ≤ 2*δ*ln h x}.indicator (fun _ => (1:ℝ)) (zsh z x) =
      (((Finset.Ico (tl h x) (th h x)).filter fun z => (sd σ h (zsh z x):ℝ) ≤ 2*δ*ln h (zsh z x)).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun z _ => by simp only [indicator,Set.mem_ofPred_eq]
  rw [q]
  have F := Nat.floor_le (show 0 ≤ 2*δ*ln h x by positivity)
  refine le_trans (Nat.cast_le.2 ?_) F
  let I : Finset ℤ := if σ = 1 then Finset.Ico (th h x-⌊2*δ*ln h x⌋₊) (th h x)
    else Finset.Ico (tl h x) (tl h x+⌊2*δ*ln h x⌋₊)
  have cI : I.card ≤ ⌊2*δ*ln h x⌋₊ := by
    show (if σ = 1 then Finset.Ico (th h x-⌊2*δ*ln h x⌋₊) (th h x)
      else Finset.Ico (tl h x) (tl h x+⌊2*δ*ln h x⌋₊)).card ≤ _
    split_ifs <;> · rw [Int.card_Ico]; omega
  refine (Finset.card_le_card fun z hz => ?_).trans cI
  rw [Finset.mem_filter,Finset.mem_Ico] at hz
  obtain ⟨z1,z2⟩ := hz
  have w := tile_zsh h hx z1
  rw [ln_zsh h hx z1] at z2
  have p : (sd σ h (zsh z x)).toNat ≤ ⌊2*δ*ln h x⌋₊ := Nat.le_floor (by
    have c : (((sd σ h (zsh z x)).toNat:ℕ):ℤ) = sd σ h (zsh z x) := by unfold sd; split_ifs <;> omega
    have c' : (((sd σ h (zsh z x)).toNat:ℕ):ℝ) = sd σ h (zsh z x) := by exact_mod_cast congrArg (Int.cast (R := ℝ)) c
    rwa [c'])
  show z ∈ if σ = 1 then Finset.Ico (th h x-⌊2*δ*ln h x⌋₊) (th h x)
    else Finset.Ico (tl h x) (tl h x+⌊2*δ*ln h x⌋₊)
  unfold sd at p
  split_ifs at p ⊢ <;> · rw [Finset.mem_Ico]; omega

/-- Long cells are rare. -/
lemma long_cells (n h : ℕ) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    nu.real {x | δ ≤ lsh n h r x} ≤ nu.real {x | r < ln n x}/δ := by
  have mE : MeasurableSet {x | r < ln n x} := measurableSet_lt measurable_const (measurable_ln n)
  have mi : Measurable ({x | r < ln n x}.indicator fun _ => (1:ℝ)) := measurable_const.indicator mE
  have b : ∀ x ∈ Xs, |{x | r < ln n x}.indicator (fun _ => (1:ℝ)) x| ≤ 1 := fun x _ => by
    unfold indicator; split_ifs <;> simp
  have e : nu.real {x | r < ln n x} = ∫ x, lsh n h r x ∂nu := by
    unfold lsh
    rw [avg_mean nu_mem h mi b,integral_indicator_const _ mE,smul_eq_mul,mul_one]
  rw [le_div_iff₀ hδ,e,mul_comm]
  refine mul_meas_ge_le_integral_of_nonneg ?_ (avg_int nu_mem h mi b) δ
  filter_upwards [ae_Xs nu_mem] with x hx
  exact div_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _) (ln_pos h hx).le

/-- The probability that log L_h/h is far from its limit. -/
noncomputable def far (e : ℝ) (h : ℕ) : ℝ := nu.real {x | e ≤ |Real.log (ln h x)/h-gam|}
lemma far_zero {e : ℝ} (he : 0 < e) : Tendsto (far e) atTop (𝓝 0) := by
  have t := tendstoInMeasure_of_tendsto_ae (μ := nu) (f := fun (h : ℕ) x => Real.log (ln h x)/h)
    (g := fun _ => gam) (fun h => ((measurable_ln h).log.div_const _).aestronglyMeasurable) growth
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendstoInMeasure_iff_dist.1 t e he)
  change Tendsto (fun h => far e h) atTop (𝓝 0)
  simpa only [ENNReal.toReal_zero,Function.comp_def,Real.dist_eq,far,Measure.real] using this

/-- **(5.12)** at one height. -/
theorem one_height {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {n h : ℕ} (hn : 0 < n) (k : n ≤ h) {e δ : ℝ} (hδ : 0 < δ) :
    nu.real {x | Real.log (1+Nr σ n h x) < Real.log δ+(gam-e)*h-(gam+e)*n} ≤
      far e h+(2*δ+far e n/δ) := by
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  have h0 : (0:ℝ) < h := Nat.cast_pos.2 (hn.trans_le k)
  set r := Real.exp ((gam+e)*n)
  have s : ({x | Real.log (1+Nr σ n h x) < Real.log δ+(gam-e)*h-(gam+e)*n} : Set (ℤ → Bool)) ≤ᵐ[nu]
      ({x | e ≤ |Real.log (ln h x)/h-gam|} ∪ ({x | (sd σ h x:ℝ) ≤ 2*δ*ln h x} ∪ {x | δ ≤ lsh n h r x}) :
        Set (ℤ → Bool)) := by
    filter_upwards [ae_Xs nu_mem] with x hx b
    by_contra c
    have c1 : ¬ e ≤ |Real.log (ln h x)/h-gam| := fun q => c (Or.inl q)
    have c2 : ¬ (sd σ h x:ℝ) ≤ 2*δ*ln h x := fun q => c (Or.inr (Or.inl q))
    have c3 : ¬ δ ≤ lsh n h r x := fun q => c (Or.inr (Or.inr q))
    have L := ln_pos h hx
    have p := one_point hσ k hx (Real.exp_pos _).le (not_le.1 c2) (not_le.1 c3).le
    have l := Real.log_le_log (by positivity) p
    rw [Real.log_mul hδ.ne' L.ne',Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp] at l
    have a := (abs_lt.1 (not_le.1 c1)).1
    have a' : gam-e < Real.log (ln h x)/h := by linarith
    rw [lt_div_iff₀ h0] at a'
    have b' : Real.log (1+Nr σ n h x) < Real.log δ+(gam-e)*h-(gam+e)*n := b
    linarith
  have f : nu.real {x | r < ln n x} ≤ far e n := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_)
    have a : (gam+e)*n < Real.log (ln n x) := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hx)).2 hx
    have a' : gam+e < Real.log (ln n x)/n := (lt_div_iff₀ n0).2 a
    have a2 : e ≤ Real.log (ln n x)/n-gam := by linarith
    exact a2.trans (le_abs_self _)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae s)).trans ?_
  refine (measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans
    (add_le_add (near_end σ h hδ.le) ((long_cells n h r hδ).trans (div_le_div_of_nonneg_right f hδ.le)))))

/-- The points with too few n-cells beside site 0 in some h-cell, n ≤ h ≤ Cn. -/
def Bad (σ : ℤ) (C n : ℕ) (ε : ℝ) : Set (ℤ → Bool) :=
  {x | ∃ h : ℕ, n ≤ h ∧ h ≤ C*n ∧ Real.log (1+Nr σ n h x) < gam*((h:ℝ)-n)-ε*n}

/-- **(5.12)**, for all heights up to Cn at once. -/
theorem five_twelve {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => nu.real (Bad σ C n ε)) atTop (𝓝 0) := by
  have g0 := gam_pos
  set e := ε/(4*(C+1)) with he
  have e0 : 0 < e := by positivity
  set b := ε/(4*(gam+1)) with hb
  have b0 : 0 < b := by positivity
  have eC : e*(C+1) = ε/4 := by rw [he]; field_simp
  have bg : b*gam ≤ ε/4 := by
    have : b*(gam+1) = ε/4 := by rw [hb]; field_simp
    linarith
  set K := ⌈2*C/b⌉₊
  rw [Metric.tendsto_atTop]
  intro κ hκ
  set δ := κ/(8*(K+1)) with hd
  have d0 : 0 < δ := by positivity
  have dK : (K+1)*(2*δ) = κ/4 := by rw [hd]; field_simp; norm_num
  set τ := κ/(4*(K+1)*(1+1/δ)) with ht
  have t0 : 0 < τ := by positivity
  have tK : (K+1)*(τ+τ/δ) = κ/4 := by rw [ht]; field_simp
  obtain ⟨N1,hN1⟩ := eventually_atTop.1 ((far_zero e0).eventually_lt_const t0)
  obtain ⟨N2,hN2⟩ := exists_nat_ge (2/b)
  obtain ⟨N3,hN3⟩ := exists_nat_ge (-Real.log δ/(ε/4))
  refine ⟨N1+N2+N3+1,fun n hn => ?_⟩
  have n0 : 0 < n := by omega
  have nr : (0:ℝ) < n := Nat.cast_pos.2 n0
  have q2 : 2 ≤ b*n := by
    have : (N2:ℝ) ≤ n := Nat.cast_le.2 (by omega)
    have := (div_le_iff₀ b0).1 (hN2.trans this)
    linarith
  have q3 : -Real.log δ ≤ ε/4*n := by
    have : (N3:ℝ) ≤ n := Nat.cast_le.2 (by omega)
    have := (div_le_iff₀ (by positivity)).1 (hN3.trans this)
    linarith
  set g := ⌊b*n⌋₊
  have g1 : (g:ℝ) ≤ b*n := Nat.floor_le (by positivity)
  have g2 : b*n/2 ≤ g := by have := Nat.lt_floor_add_one (b*n); linarith
  have gp : 0 < g := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) g2)
  have s : Bad σ C n ε ∩ Xs ⊆ ⋃ i ∈ Finset.range (K+1),
      {x | Real.log (1+Nr σ n (n+g*i) x) < Real.log δ+(gam-e)*((n+g*i:ℕ):ℝ)-(gam+e)*n} := by
    rintro x ⟨⟨h,h1,h2,h3⟩,hx⟩
    have dm := Nat.div_add_mod (h-n) g
    have ml := Nat.mod_lt (h-n) gp
    set i := (h-n)/g
    have le : n+g*i ≤ h := by omega
    have lt : h < n+g*i+g := by omega
    have le' : (((n+g*i:ℕ):ℝ)) ≤ h := Nat.cast_le.2 le
    have lt' : (h:ℝ) ≤ ((n+g*i:ℕ):ℝ)+g := by exact_mod_cast lt.le
    have hC : (h:ℝ) ≤ C*n := by exact_mod_cast h2
    refine mem_biUnion (x := i) (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.cast_le (α := ℝ).1 ?_)))) ?_
    · refine le_trans ?_ (Nat.le_ceil _)
      rw [le_div_iff₀ b0]
      have a : (g:ℝ)*i ≤ C*n := by
        have : (g*i:ℕ) ≤ C*n := by omega
        exact_mod_cast this
      have c : b*n/2*i ≤ C*n := (mul_le_mul_of_nonneg_right g2 (Nat.cast_nonneg _)).trans a
      have : ((i:ℝ)*b)*n ≤ (2*C)*n := by linarith
      exact le_of_mul_le_mul_right this nr
    · have m : (Nr σ n (n+g*i) x:ℝ) ≤ Nr σ n h x := Nat.cast_le.2 (Nr_mono σ n le hx)
      have l := Real.log_le_log (by positivity) (show 1+(Nr σ n (n+g*i) x:ℝ) ≤ 1+Nr σ n h x by linarith)
      show Real.log (1+Nr σ n (n+g*i) x) < Real.log δ+(gam-e)*((n+g*i:ℕ):ℝ)-(gam+e)*n
      refine lt_of_le_of_lt l (h3.trans_le ?_)
      have a1 := mul_le_mul_of_nonneg_left lt' g0.le
      have a2 := mul_le_mul_of_nonneg_left g1 g0.le
      have a3 := mul_le_mul_of_nonneg_left (le'.trans hC) e0.le
      have a4 := mul_le_mul_of_nonneg_right bg nr.le
      have a5 : e*(C+1)*n = ε/4*n := by rw [eC]
      have a6 : 0 < ε*n := by positivity
      linarith
  have M : nu.real (Bad σ C n ε) ≤ nu.real (Bad σ C n ε ∩ Xs) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ((ae_Xs nu_mem).mono fun x hx b => ⟨b,hx⟩))
  have B := (M.trans (measureReal_mono s (measure_ne_top _ _))).trans (measureReal_biUnion_finset_le _ _)
  have T := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (K+1)) =>
    (one_height hσ n0 (show n ≤ n+g*i by omega) (e := e) d0).trans
      (show _ ≤ τ+(2*δ+τ/δ) from add_le_add (hN1 _ (by omega)).le (add_le_add le_rfl
        (div_le_div_of_nonneg_right (hN1 n (by omega)).le d0.le)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at T
  rw [Nat.cast_add,Nat.cast_one] at T
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have := B.trans T
  nlinarith

/-- **Theorem R(c)**, second part: ν(τ_n ≥ e^{(θ·gam − ε)n}) ≥ U(n,⌈θn⌉) − o(1). -/
theorem theorem_R_c_prob {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {θ ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop, UU n ⌈θ*n⌉₊-κ ≤ nu.real {x | Real.exp ((gam*θ-ε)*n) ≤ tau σ n 1 x} := by
  filter_upwards [(five_twelve hσ (⌈θ⌉₊+2) hε).eventually_lt_const hκ,eventually_gt_atTop 0] with n b n0
  have nr : (1:ℝ) ≤ n := Nat.one_le_cast.2 n0
  have up : n+⌈θ*n⌉₊ ≤ (⌈θ⌉₊+2)*n := by
    have : ⌈θ*n⌉₊ ≤ ⌈θ⌉₊*n := Nat.ceil_le.2 (by
      push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil θ) (Nat.cast_nonneg _))
    nlinarith
  have s : ({x | Once n (n+⌈θ*n⌉₊) x} : Set (ℤ → Bool)) ≤ᵐ[nu]
      ({x | Real.exp ((gam*θ-ε)*n) ≤ tau σ n 1 x} ∪ Bad σ (⌈θ⌉₊+2) n ε : Set (ℤ → Bool)) := by
    filter_upwards [ae_Xs nu_mem,copies_ae σ n 1] with x hx c o
    by_cases p : x ∈ Bad σ (⌈θ⌉₊+2) n ε
    · exact Or.inr p
    refine Or.inl ?_
    have q : gam*(((n+⌈θ*n⌉₊:ℕ):ℝ)-n)-ε*n ≤ Real.log (1+Nr σ n (n+⌈θ*n⌉₊) x) :=
      not_lt.1 fun l => p ⟨_,Nat.le_add_right _ _,up,l⟩
    have t := once_tau hσ (Nat.le_add_right _ _) hx o c
    have t' : 1+(Nr σ n (n+⌈θ*n⌉₊) x:ℝ) ≤ tau σ n 1 x := by exact_mod_cast t
    refine le_trans ?_ t'
    rw [← Real.le_log_iff_exp_le (by positivity)]
    refine le_trans ?_ q
    push_cast
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil (θ*n)) gam_pos.le
    linarith
  have := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae s)).trans (measureReal_union_le _ _)
  change UU n ⌈θ*n⌉₊ ≤ _ at this
  linarith

/-- **Theorem R(c)**, first part: 𝔼 log τ_n ≥ gam·Σ_{r=1}^{R(n)} U(n,r) − o(n), for R(n) ≤ Bn. -/
theorem theorem_R_c {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {B : ℕ} {R : ℕ → ℕ} (hR : ∀ n, R n ≤ B*n) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      gam*∑ r ∈ Finset.range (R n), UU n (r+1)-ε*n ≤ ∫ x, Real.log (tau σ n 1 x) ∂nu := by
  have g0 := gam_pos
  filter_upwards [(five_twelve hσ (B+1) (half_pos hε)).eventually_lt_const
    (show 0 < ε/(2*(gam*B+1)) by positivity)] with n b
  set T := toMeasurable nu (Bad σ (B+1) n (ε/2))
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  have eT : nu.real T = nu.real (Bad σ (B+1) n (ε/2)) := congrArg ENNReal.toReal (measure_toMeasurable _)
  have kb : ∀ᵐ x ∂nu, n ≤ kk n (n+R n) x ∧ kk n (n+R n) x ≤ n+R n := by
    filter_upwards [ae_Xs nu_mem] with x hx
    have := kk_spec (Nat.le_add_right n (R n)) hx
    exact ⟨this.1,this.2.1⟩
  have Ik : Integrable (fun x => (kk n (n+R n) x:ℝ)-n) nu := by
    refine .of_bound ((measurable_from_nat.comp (measurable_kk n (n+R n))).sub_const _).aestronglyMeasurable (R n) ?_
    filter_upwards [kb] with x h
    have h1 : (n:ℝ) ≤ kk n (n+R n) x := Nat.cast_le.2 h.1
    have h2 : (kk n (n+R n) x:ℝ) ≤ n+R n := by exact_mod_cast h.2
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith
  have IT : Integrable (T.indicator fun _ => gam*(B*n)) nu := (integrable_const _).indicator mT
  have I1 : Integrable (fun x => gam*((kk n (n+R n) x:ℝ)-n)-ε/2*n) nu := (Ik.const_mul _).sub (integrable_const _)
  have w : ∀ᵐ x ∂nu, gam*((kk n (n+R n) x:ℝ)-n)-ε/2*n-T.indicator (fun _ => gam*(B*n)) x ≤
      Real.log (tau σ n 1 x) := by
    filter_upwards [ae_Xs nu_mem,copies_ae σ n 1,kb] with x hx c k
    have k2 : (kk n (n+R n) x:ℝ)-n ≤ B*n := by
      have : kk n (n+R n) x ≤ n+B*n := k.2.trans (Nat.add_le_add_left (hR n) n)
      have : (kk n (n+R n) x:ℝ) ≤ n+B*n := by exact_mod_cast this
      linarith
    by_cases p : x ∈ T
    · rw [indicator_of_mem p]
      have := mul_le_mul_of_nonneg_left k2 g0.le
      have l := Real.log_natCast_nonneg (tau σ n 1 x)
      have : 0 ≤ ε/2*n := by positivity
      linarith
    · rw [indicator_of_notMem p,sub_zero]
      have p' : x ∉ Bad σ (B+1) n (ε/2) := fun q => p (subset_toMeasurable _ _ q)
      have q := not_lt.1 fun l => p' ⟨kk n (n+R n) x,k.1,by
        have := hR n; have := k.2; rw [add_mul,one_mul]; omega,l⟩
      refine q.trans (Real.log_le_log (by positivity) ?_)
      exact_mod_cast once_tau hσ k.1 hx (kk_spec (Nat.le_add_right n (R n)) hx).2.2.1 c
  have := integral_mono_ae (I1.sub IT) (theorem_R_a σ n le_rfl).1 w
  refine le_trans ?_ this
  have e : ∫ x, (gam*((kk n (n+R n) x:ℝ)-n)-ε/2*n-T.indicator (fun _ => gam*(B*n)) x) ∂nu =
      gam*∑ r ∈ Finset.range (R n), UU n (r+1)-ε/2*n-nu.real T*(gam*(B*n)) := by
    rw [integral_sub I1 IT,integral_sub (Ik.const_mul _) (integrable_const _),integral_const_mul,mean_K,
      integral_indicator_const _ mT,integral_const,probReal_univ,one_smul,smul_eq_mul]
  refine le_trans ?_ (le_of_eq e.symm)
  rw [eT]
  have z : nu.real (Bad σ (B+1) n (ε/2))*(gam*(B*n)) ≤ ε/2*n := by
    have a := mul_le_mul_of_nonneg_right b.le (show 0 ≤ gam*(B*n) by positivity)
    refine a.trans ?_
    have c : ε/(2*(gam*B+1))*(gam*B) ≤ ε/2 := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have := mul_le_mul_of_nonneg_right c (Nat.cast_nonneg (α := ℝ) n)
    linarith
  linarith

end Kol.Sr
#print axioms Kol.Sr.theorem_R_c_prob
#print axioms Kol.Sr.theorem_R_c
