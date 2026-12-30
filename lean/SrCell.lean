import SrInfo
import DkSite

/-! short-returns, Section 5: the frequencies of the types of n-cells under a law, (5.1) and (5.2),
and the recursion behind Proposition 6.

A type of height n is given by its key `kz n x`; the n-cell of site 0 starts at the site `tl n x`. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- The mass of the sites at which an n-cell of type v starts. -/
noncomputable def W0 (η : Law) (n : ℕ) (v : List Bool) : ℝ := η.real (Of n v 0)
/-- a_n: the mass of the sites at which an n-cell starts. -/
noncomputable def aa (η : Law) (n : ℕ) : ℝ := η.real {x | tl n x = 0}
/-- f_n(v): the probability of the type v, given that an n-cell starts at site 0. -/
noncomputable def fq (η : Law) (n : ℕ) (v : List Bool) : ℝ := W0 η n v/aa η n

lemma W0_nonneg (n : ℕ) (v : List Bool) : 0 ≤ W0 η n v := measureReal_nonneg
lemma aa_nonneg (n : ℕ) : 0 ≤ aa η n := measureReal_nonneg
lemma fq_nonneg (n : ℕ) (v : List Bool) : 0 ≤ fq η n v := div_nonneg (W0_nonneg _ _) (aa_nonneg _)

lemma Xs_inter (hη : η ∈ MX) (S : Set (ℤ → Bool)) : η.real (Xs ∩ S) = η.real S :=
  measureReal_congr (by filter_upwards [ae_Xs hη] with x hx; exact and_iff_right hx)

lemma aa_sum (hη : η ∈ MX) (n : ℕ) : aa η n = ∑ v ∈ KS n, W0 η n v := by
  have := MX.prob hη
  rw [aa,← sum_kz n]
  refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
  ext x; simp only [Of,Set.mem_inter_iff,Set.mem_ofPred_eq,Nat.cast_zero,neg_zero]; exact and_comm

lemma W0_succ (hη : η ∈ MX) (n : ℕ) (w : List Bool) :
    W0 η (n+1) (w ++ [false])+W0 η (n+1) (w ++ [true]) = W0 (Palm η) n w/mb (Palm η) := by
  have := MX.prob hη
  let S := Bs ∩ Dz ⁻¹' Of n w 0
  have h (b : Bool) : W0 η (n+1) (w ++ [b]) = η.real (S ∩ at0 b) := measureReal_congr (by
    filter_upwards [ae_Xs hη] with x hx using mem_Of_succ n w b hx)
  have d : S ∩ at0 false = S \ at0 true := by
    ext x; simp only [Set.mem_inter_iff,Set.mem_sdiff,at0,Set.mem_ofPred_eq]; cases x 0 <;> simp
  have p : (Palm η).real (Of n w 0) = (η.real Bs)⁻¹*η.real S := by
    rw [measureReal_def,Palm_apply η (measurableSet_Of n w 0),ENNReal.toReal_mul,ENNReal.toReal_inv]; rfl
  have m : 0 < mb (Palm η) := by linarith [(TZ.mb_bounds (MX.palm_mem hη)).1]
  rw [h,h,d,add_comm,measureReal_inter_add_sdiff (meas_at0 true)]
  change _ = (Palm η).real (Of n w 0)/_
  rw [p,Bs_real hη,inv_inv]; field_simp

lemma aa_succ (hη : η ∈ MX) (n : ℕ) : aa η (n+1) = aa (Palm η) n/mb (Palm η) := by
  rw [aa_sum hη,sum_KS_succ,aa_sum (MX.palm_mem hη),Finset.sum_div]
  exact Finset.sum_congr rfl fun w _ => W0_succ hη n w

lemma aa_pos (n : ℕ) : ∀ {η : Law}, η ∈ MX → 0 < aa η n := by
  induction n with
  | zero =>
    intro η h
    have := MX.prob h
    have : {x | tl 0 x = 0} = (univ : Set (ℤ → Bool)) := by ext x; simp [tl]
    rw [aa,this,probReal_univ]; exact one_pos
  | succ n ih =>
    intro η h
    rw [aa_succ h]
    exact div_pos (ih (MX.palm_mem h)) (by linarith [(TZ.mb_bounds (MX.palm_mem h)).1])

/-- The frequencies are a probability vector. -/
theorem fq_sum (hη : η ∈ MX) (n : ℕ) : ∑ v ∈ KS n, fq η n v = 1 := by
  simp only [fq]
  rw [← Finset.sum_div,← aa_sum hη,div_self (aa_pos n hη).ne']

/-- **(5.1)**, first part. -/
theorem five_one (hη : η ∈ MX) (n : ℕ) {v : List Bool} {j : ℕ} (hj : j < Lty v) :
    η.real (Of n v j) = aa η n*fq η n v := by
  have h := offset_uniform hη inv_Xs n hj
  rw [Xs_inter hη,Xs_inter hη] at h
  rw [h,fq,mul_div_cancel₀ _ (aa_pos n hη).ne']; rfl

/-- **(5.1)**, second part. -/
theorem five_one' (hη : η ∈ MX) (n : ℕ) (v : List Bool) :
    η.real {x | kz n x = v} = aa η n*Lty v*fq η n v := by
  have h := mass_key hη inv_Xs n v
  rw [Xs_inter hη,Xs_inter hη] at h
  have := (aa_pos n hη).ne'
  rw [h,fq,W0]; field_simp

/-- **(5.2)**: the types that differ only in the last letter. -/
theorem five_two (hη : η ∈ MX) (n : ℕ) (w : List Bool) :
    fq η (n+1) (w ++ [false])+fq η (n+1) (w ++ [true]) = fq (Palm η) n w := by
  have a := (aa_pos n (MX.palm_mem hη)).ne'
  have m : mb (Palm η) ≠ 0 := by linarith [(TZ.mb_bounds (MX.palm_mem hη)).1]
  unfold fq
  rw [← add_div,W0_succ hη,aa_succ hη]; field_simp

lemma qq_eq (hη : η ∈ MX) (n : ℕ) : ∀ᵐ x ∂η, qq η n x = aa η n*fq η n (kz n x) := by
  filter_upwards [ae_Xs hη] with x hx
  have t := tl_nonpos_th_pos n hx
  have l := ln_int n hx
  rw [← five_one hη n (j := (-tl n x).toNat) (by omega)]
  refine measureReal_congr ?_
  filter_upwards [ae_Xs hη] with y hy
  change (y 0 = x 0 ∧ addr n y = addr n x) ↔ (kz n y = kz n x ∧ tl n y = -(((-tl n x).toNat : ℕ):ℤ))
  rw [addr_iff_key n hy hx,show -(((-tl n x).toNat : ℕ):ℤ) = tl n x by omega]

/-- One more letter, for one law. -/
lemma step_law (hη : η ∈ MX) (n : ℕ) : ∀ᵐ x ∂η, -Real.log (fq η (n+1) (kz (n+1) x)) =
    -Real.log (sh η (n+1) x)+-Real.log (fq (Palm η) n (kz n (DD x))) := by
  have := MX.prob hη
  have hp := MX.palm_mem hη
  have := MX.prob hp
  filter_upwards [qq_eq hη (n+1),dd_ae hη (qq_eq hp n),pos_cells (η := η),
    dd_ae hη (pos_cells (η := Palm η)),ae_Xs hη] with x a b c d hx
  have c : 0 < qq η (n+1) x := c _
  have d : 0 < qq (Palm η) n (DD x) := d _
  have e := qq_succ hη n hx c
  rw [a] at c e
  rw [b] at d e
  have p := aa_pos (n+1) hη
  have q := aa_pos n hp
  have m : 0 < mb (Palm η) := by linarith [(TZ.mb_bounds hp).1]
  rw [Real.log_mul p.ne' (pos_of_mul_pos_right c p.le).ne',
    Real.log_mul q.ne' (pos_of_mul_pos_right d q.le).ne',aa_succ hη,Real.log_div q.ne' m.ne'] at e
  linarith

/-! ### The integrand −log f_n(T_n(x); Ξ) -/
/-- −log of the frequency of the type of the n-cell of site 0 in the ergodic component. -/
noncomputable def ph (n : ℕ) (x : ℤ → Bool) : ℝ := -Real.log (fq (Kp x) n (kz n x))

lemma meas_key (n : ℕ) {F : List Bool → (ℤ → Bool) → ℝ} (h : ∀ v, Measurable (F v)) :
    Measurable fun x => F (kz n x) x := by
  classical
  have : (fun x => F (kz n x) x) = fun x => ∑ v ∈ KS n, {y | kz n y = v}.indicator (F v) x := by
    funext x
    rw [Finset.sum_eq_single_of_mem _ (kz_mem_KS n x)]
    · rw [indicator_of_mem]; rfl
    · intro v _ hv; rw [indicator_of_notMem]; exact fun k => hv k.symm
  rw [this]
  exact Finset.measurable_sum _ fun v _ => (h v).indicator (measurableSet_kz_eq n v)

lemma meas_real {E : Set (ℤ → Bool)} (hE : MeasurableSet E) : Measurable fun η : Law => η.real E :=
  (Measure.measurable_coe hE).ennreal_toReal
lemma meas_tl (n : ℕ) : MeasurableSet {x | tl n x = 0} := (measurable_tl n) (measurableSet_singleton 0)
lemma meas_fq (n : ℕ) (v : List Bool) : Measurable fun η : Law => fq η n v :=
  (meas_real (measurableSet_Of n v 0)).div (meas_real (meas_tl n))
lemma measurable_ph (n : ℕ) : Measurable (ph n) :=
  meas_key n (F := fun v x => -Real.log (fq (Kp x) n v)) fun v => ((meas_fq n v).comp measurable_Kp).log.neg

lemma ph_nonneg (n : ℕ) : ∀ᵐ x ∂nu, 0 ≤ ph n x := by
  filter_upwards [kp_good] with x g
  refine neg_nonneg.2 (Real.log_nonpos (fq_nonneg _ _) ?_)
  rw [← fq_sum g.1 n]
  exact Finset.single_le_sum (f := fun v => fq (Kp x) n v) (fun v _ => fq_nonneg n v) (kz_mem_KS n x)

/-- **Step 1 of Proposition 6**: one more letter. -/
theorem ph_succ (n : ℕ) : ∀ᵐ x ∂nu, ph (n+1) x = ls n x+ph n (DD x) := by
  refine ae_comp (measurableSet_eq_fun (measurable_ph _)
    ((measurable_ls n).add ((measurable_ph n).comp measurable_DD))) ?_
  filter_upwards [good_ae,kp_self,kp_good] with ω a b g
  filter_upwards [a,b,step_law g.1 n] with x a b c
  have k : Kp (DD x) = Palm (Kp x) := (a 0).2.2.1
  rw [ph,ls,ph,k,b]; exact c

lemma ls_dom : ∃ G : (ℤ → Bool) → ℝ, Integrable G nu ∧ ∀ᵐ x ∂nu, ∀ n, |ls n x| ≤ G x := by
  obtain ⟨G,hG,bG⟩ := dom_tail (η := nu) (f := ls) measurable_ls (by norm_num) ls_tail (p := 1) one_pos
  refine ⟨G,hG,?_⟩
  filter_upwards [bG,kp_good] with x a g j
  have := a j (ls_nonneg j g)
  rwa [Real.rpow_one,← abs_of_nonneg (ls_nonneg j g)] at this
lemma ls_int (n : ℕ) : Integrable (ls n) nu := by
  obtain ⟨G,hG,b⟩ := ls_dom
  exact hG.mono' (measurable_ls n).aestronglyMeasurable (b.mono fun x h => h n)

lemma kz0 : ({y | kz 0 y = kz 0 x} : Set (ℤ → Bool)) = at0 (x 0) := by
  ext y; simp [kz_zero,at0]
lemma fq_zero (hη : η ∈ MX) : fq η 0 (kz 0 x) = η.real (at0 (x 0)) := by
  have := MX.prob hη
  have h : {x | tl 0 x = 0} = (univ : Set (ℤ → Bool)) := by ext x; simp [tl]
  have h' : Of 0 (kz 0 x) 0 = at0 (x 0) := by
    rw [← kz0]; ext y; simp [Of,tl]
  rw [fq,aa,h,probReal_univ,div_one,W0,h']

theorem ph_int (n : ℕ) : Integrable (ph n) nu := by
  induction n with
  | zero =>
    refine .of_bound (measurable_ph 0).aestronglyMeasurable (Real.log 3) ?_
    filter_upwards [kp_good,ph_nonneg 0] with x g h
    have q := qq_zero g x
    have e : qq (Kp x) 0 x = fq (Kp x) 0 (kz 0 x) := by
      rw [fq_zero g.1,qq]; congr 1; ext y
      exact ⟨fun h => h.1,fun h => ⟨h,Subsingleton.elim _ _⟩⟩
    rw [e] at q
    have := Real.log_le_log (by norm_num) q
    rw [one_div,Real.log_inv] at this
    rw [Real.norm_eq_abs,abs_of_nonneg h,ph]; linarith
  | succ n ih =>
    have : Integrable (fun x => ph n (DD x)) nu :=
      Integrable.comp_measurable (f := DD) (np_int ih) measurable_DD
    exact ((ls_int n).add this).congr ((ph_succ n).mono fun x h => h.symm)

/-! ### Change of row -/
lemma kz_cpl_iff (n : ℕ) : kz n (cpl y) = kz n (cpl x) ↔ kz n y = kz n x := by
  cases n with
  | zero => simp [kz_zero,cpl]
  | succ n =>
    rw [kz_cpl,kz_cpl,kz_succ,kz_succ]
    simp only [List.append_singleton_inj,Bool.not_inj_iff]

lemma fq_cpl (n : ℕ) (x : ℤ → Bool) : fq (η.map cpl) n (kz n (cpl x)) = fq η n (kz n x) := by
  unfold fq W0 aa
  rw [map_measureReal_apply measurable_cpl' (measurableSet_Of _ _ _),
    map_measureReal_apply measurable_cpl' (meas_tl n)]
  congr 2
  · ext y; simp only [Of,Set.mem_preimage,Set.mem_inter_iff,Set.mem_ofPred_eq,kz_cpl_iff,tl_cpl]
  · ext y; simp only [Set.mem_preimage,Set.mem_ofPred_eq,tl_cpl]

/-- The part of the entropy on the sites with the letter b. -/
noncomputable def Pb (n : ℕ) (b : Bool) (η : Law) : ℝ :=
  ∫ x in at0 b, -Real.log (fq η n (kz n x)) ∂η

lemma fm_kz (n : ℕ) : Fm (kz n) where
  fin := (KS n).finite_toSet.subset (by rintro _ ⟨x,rfl⟩; exact kz_mem_KS n x)
  meas v := measurableSet_kz_eq n v

lemma Pb_cpl (n : ℕ) (b : Bool) (η : Law) : Pb n b (η.map cpl) = Pb n (!b) η := by
  unfold Pb
  rw [setIntegral_map (meas_at0 b) ((fm_kz n).measurable fun v => -Real.log (fq (η.map cpl) n v)).aestronglyMeasurable
    measurable_cpl'.aemeasurable]
  have : cpl ⁻¹' at0 b = at0 (!b) := by
    ext x; simp only [at0,Set.mem_preimage,Set.mem_ofPred_eq,cpl]; cases x 0 <;> cases b <;> simp
  rw [this]; simp only [fq_cpl]

lemma Pb_eq [IsFiniteMeasure η] (n : ℕ) (b : Bool) :
    Pb n b η = ∑ v ∈ KS n, η.real ({x | kz n x = v} ∩ at0 b)*-Real.log (fq η n v) := by
  rw [Pb,(fm_kz n).int_eq (kz_mem_KS n) fun v => -Real.log (fq η n v)]
  exact Finset.sum_congr rfl fun v _ => by rw [measureReal_restrict_apply (measurableSet_kz_eq n v)]

lemma ph_part (n : ℕ) (b : Bool) : ∫ x in at0 b, ph n x ∂nu = Ex (Pb n b) := by
  rw [← integral_indicator (meas_at0 b),int_comp ((ph_int n).indicator (meas_at0 b))]
  refine integral_congr_ae ?_
  filter_upwards [kp_self] with ω a
  change _ = ∫ x in at0 b, _ ∂Kp ω
  rw [← integral_indicator (meas_at0 b)]
  refine integral_congr_ae ?_
  filter_upwards [a] with x h
  simp only [indicator]; split_ifs
  · rw [ph,h]
  · rfl

lemma ph_half (n : ℕ) : ∫ x in at0 true, ph n x ∂nu = ∫ x in at0 false, ph n x ∂nu := by
  let G (b : Bool) (η : Law) : ℝ := ∑ v ∈ KS n, η.real ({x | kz n x = v} ∩ at0 b)*-Real.log (fq η n v)
  have m (b : Bool) : Measurable (G b) := Finset.measurable_sum _ fun v _ =>
    (meas_real ((measurableSet_kz_eq n v).inter (meas_at0 b))).mul (meas_fq n v).log.neg
  have e (b : Bool) : Ex (Pb n b) = Ex (G b) := ex_congr fun η g => by
    have := MX.prob g.1; exact Pb_eq n b
  rw [ph_part,ph_part,e true,← ex_cpl (m true),e false]
  refine ex_congr fun η g => ?_
  have := MX.prob g.1
  have := MX.prob g.cpl.1
  change G true (η.map cpl) = G false η
  rw [show G true (η.map cpl) = Pb n true (η.map cpl) from (Pb_eq n true).symm,
    show G false η = Pb n false η from (Pb_eq n false).symm,Pb_cpl]; rfl

/-- **Step 2 of Proposition 6**: the change of row. -/
theorem change_row (n : ℕ) : ∫ x, ph n (DD x) ∂nu = ∫ x, ph n x ∂nu := by
  have i := ph_int n
  have a : ∫ x, ph n (DD x) ∂nu = ∫ x, ph n x ∂np :=
    (integral_map measurable_DD.aemeasurable (measurable_ph n).aestronglyMeasurable).symm
  have s := integral_add_compl (meas_at0 true) i
  have c : (at0 true)ᶜ = at0 false := by
    ext x; simp only [at0,Set.mem_compl_iff,Set.mem_ofPred_eq]; cases x 0 <;> simp
  rw [c,← ph_half] at s
  rw [a,np_eq,integral_add_measure (i.smul_measure_nnreal) (i.restrict.smul_measure_nnreal),
    integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  change ((2/3 : NNReal):ℝ)*_+((2/3 : NNReal):ℝ)*_ = _
  push_cast; linarith

/-- A_n, the mean of −log f_n(T_n(x); Ξ). -/
noncomputable def An (n : ℕ) : ℝ := ∫ x, ph n x ∂nu

theorem An_step (n : ℕ) : An (n+1) = An n+∫ x, ls n x ∂nu := by
  have : Integrable (fun x => ph n (DD x)) nu :=
    Integrable.comp_measurable (f := DD) (np_int (ph_int n)) measurable_DD
  rw [An,integral_congr_ae (ph_succ n),integral_add (ls_int n) this,change_row,add_comm]; rfl

end Kol.Sr
#print axioms Kol.Sr.An_step
#print axioms Kol.Sr.five_two
