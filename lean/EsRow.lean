import EsBridge
import SrHalf
import SrMeanB

/-! even-stretches, (2.2) and the two means: the increments of ℓ_h = 𝔼 log L_h do not increase, so
each is at least g·log 2 = gam; and the mean of log|t| for the tile t of height d in the row n is ℓ_d. -/
namespace Kol.Es
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.Sr (Fm ms ms_pos Hc Hc_mono Hc_JJ JJ fm_kz log_ln_int)
open Kol.OM (cpl)
variable {x y : ℤ → Bool}

lemma th_cpl (n : ℕ) (x : ℤ → Bool) : th n (cpl x) = th n x := by
  cases n with
  | zero => rfl
  | succ n => simp only [th,DD_cpl,st_cpl,hd_cpl,rs_cpl]
lemma ln_cpl (n : ℕ) (x : ℤ → Bool) : ln n (cpl x) = ln n x := by rw [ln,ln,th_cpl,tl_cpl]
lemma it_cpl (n : ℕ) (x : ℤ → Bool) : DD^[n+1] (cpl x) = DD^[n+1] x := by
  rw [Function.iterate_succ_apply,DD_cpl,← Function.iterate_succ_apply]
lemma JJ_cpl (m : ℕ) (x : ℤ → Bool) : JJ m (cpl x) = JJ m x := by
  cases m with
  | zero => simp only [JJ,Function.iterate_zero,id,dig_cpl]; rfl
  | succ m => simp only [JJ,it_cpl]

/-- For an event that is invariant under the exchange, the letter at the start of the cell is fair. -/
lemma half_inv {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (i : cpl ⁻¹' E = E) (n : ℕ) (b : Bool) :
    nu.real (E ∩ {x | FG.ph n x = b}) = nu.real E/2 := by
  have m (b : Bool) : MeasurableSet {x : ℤ → Bool | FG.ph n x = b} := by
    have : {x : ℤ → Bool | FG.ph n x = b} = {x | (kz n x).getLast? = some b} ∪
        ({x : ℤ → Bool | FG.ph n x = b} \ {x | (kz n x).getLast? = some b}) := by
      ext x; simp only [mem_union,Set.mem_sdiff,mem_ofPred_eq]
      constructor
      · intro h; exact (Classical.em _).imp id fun q => ⟨h,q⟩
      · rintro (h | h)
        · cases n with
          | zero => rw [kz_zero] at h; simpa [FG.ph,tl] using h
          | succ n => rw [kz_succ,List.getLast?_concat] at h; exact Option.some.inj h
        · exact h.1
    have e : ({x : ℤ → Bool | FG.ph n x = b} \ {x | (kz n x).getLast? = some b}) = ∅ := by
      refine eq_empty_of_forall_notMem fun x ⟨h,q⟩ => q ?_
      have h : FG.ph n x = b := h
      cases n with
      | zero => change (kz 0 x).getLast? = _; rw [kz_zero]; simpa [FG.ph,tl] using h
      | succ n => change (kz (n+1) x).getLast? = _; rw [kz_succ,List.getLast?_concat,h]
    rw [this,e,union_empty]
    exact (fm_kz n).set {v | v.getLast? = some b}
  have s : nu.real (E ∩ {x | FG.ph n x = b}) = nu.real (E ∩ {x | FG.ph n x = !b}) := by
    conv_lhs => rw [← nu_cpl]
    rw [map_measureReal_apply measurable_cpl' (hE.inter (m b)),preimage_inter,i]
    congr 2; ext x
    simp only [mem_preimage,mem_ofPred_eq,ph_cpl]
    cases FG.ph n x <;> cases b <;> decide
  have a := measureReal_inter_add_sdiff (μ := nu) (s := E) (m b)
  have c : E \ {x | FG.ph n x = b} = E ∩ {x | FG.ph n x = !b} := by
    ext x; simp only [Set.mem_sdiff,mem_inter_iff,mem_ofPred_eq]
    cases FG.ph n x <;> cases b <;> simp
  rw [c,← s] at a; linarith

/-- An invariant event has the same probability in the next row. -/
lemma row_inv {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (i : cpl ⁻¹' E = E) :
    nu.real (DD ⁻¹' E) = nu.real E := by
  have a := np_apply hE
  rw [np,map_measureReal_apply measurable_DD hE,show at0 true = {x | FG.ph 0 x = true} from rfl,
    half_inv hE i] at a
  rw [a]; ring

/-- An invariant function has the same mean in the next row. -/
lemma mean_inv {F : (ℤ → Bool) → ℝ} (m : Measurable F) (hi : Integrable F nu)
    (c : ∀ x, F (cpl x) = F x) : ∫ x, F (DD x) ∂nu = ∫ x, F x ∂nu := by
  have a : ∫ x, F (DD x) ∂nu = ∫ x, F x ∂np :=
    (integral_map measurable_DD.aemeasurable m.aestronglyMeasurable).symm
  have s := integral_add_compl (meas_at0 true) hi
  have k : (at0 true)ᶜ = at0 false := by
    ext x; simp only [at0,Set.mem_compl_iff,Set.mem_ofPred_eq]; cases x 0 <;> simp
  have h : ∫ x in at0 true, F x ∂nu = ∫ x in at0 false, F x ∂nu := by
    conv_lhs => rw [← nu_cpl]
    rw [setIntegral_map (meas_at0 true) m.aestronglyMeasurable measurable_cpl'.aemeasurable]
    have : cpl ⁻¹' at0 true = at0 false := by
      ext x; simp only [at0,Set.mem_preimage,Set.mem_ofPred_eq,cpl]; cases x 0 <;> simp
    rw [this]; simp only [c]
  rw [k,← h] at s
  rw [a,np_eq,integral_add_measure (hi.smul_measure_nnreal) (hi.restrict.smul_measure_nnreal),
    integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  change ((2/3 : NNReal):ℝ)*_+((2/3 : NNReal):ℝ)*_ = _
  push_cast; linarith

/-- ℓ_h, in nats: the mean of the logarithm of the length of the tile of height h around place 0. -/
noncomputable def el (h : ℕ) : ℝ := ∫ x, Real.log (ln h x) ∂nu

lemma el_zero : el 0 = 0 := by
  have : (fun x => Real.log (ln 0 x)) = fun _ => 0 := by
    funext x; simp [ln,tl,th]
  rw [el,this,integral_zero]

/-- **The first of the two means**: the tile of height d in the row n has 𝔼 log|t| = ℓ_d. -/
theorem mean_row (n d : ℕ) : ∫ x, Real.log (ln d (DD^[n] x)) ∂nu = el d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have mm : Measurable fun x => Real.log (ln d (DD^[n] x)) :=
      ((measurable_ln d).comp (measurable_DD.iterate n)).log
    refine mean_inv (F := fun x => Real.log (ln d (DD^[n] x))) mm
      (.of_bound mm.aestronglyMeasurable (d*Real.log 2) ?_) fun x => ?_
    · filter_upwards [ae_Xs nu_mem] with x hx
      have b := log_ln_bounds d (it_Xs' n hx)
      rw [Real.norm_eq_abs,abs_of_nonneg b.1]; exact b.2
    · cases n with
      | zero => exact congrArg Real.log (ln_cpl d x)
      | succ n => rw [it_cpl]

/-! ### The increments do not increase -/

/-- The string of the tile of height m+1 without its last letter. -/
def ka (m : ℕ) (x : ℤ → Bool) : List Bool := kz m (DD x)

lemma fm_J (m : ℕ) : Fm (JJ m) where
  fin := toFinite _
  meas b := by
    have : Measurable fun x : ℤ → Bool => dig (DD^[m] x) := measurable_dig.comp (measurable_DD.iterate m)
    exact this (MeasurableSet.of_discrete (s := {a | decide (a = 2) = b}))
lemma fm_ka (m : ℕ) : Fm (ka m) where
  fin := (KS m).finite_toSet.subset (by rintro _ ⟨x,rfl⟩; exact kz_mem_KS m _)
  meas v := measurable_DD (measurableSet_kz_eq m v)

lemma ms_drop {ι : Type*} {c : (ℤ → Bool) → ι} (hc : ∀ i, MeasurableSet {y | c y = i})
    (i : ∀ x, c (cpl x) = c x) (m : ℕ) (x : ℤ → Bool) :
    ms nu (fun y => (c y,FG.ph m y)) x = ms nu c x/2 := by
  rw [ms,ms,← half_inv (hc (c x)) (by ext y; simp only [mem_preimage,mem_ofPred_eq,i]) m (FG.ph m x)]
  congr 1; ext y; exact Prod.mk_inj

/-- The last letter of the string says nothing on the half. -/
lemma Hc_drop (m : ℕ) : Hc nu (JJ m) (kz (m+1)) = Hc nu (JJ m) (ka m) := by
  unfold Hc
  congr 1; funext x
  have ik (x : ℤ → Bool) : ka m (cpl x) = ka m x := by rw [ka,ka,DD_cpl]
  have a := ms_drop (fm_ka m).meas ik (m+1) x
  have b := ms_drop ((fm_J m).pair (fm_ka m)).meas (fun x => by rw [JJ_cpl,ik]) (m+1) x
  have a' : ms nu (kz (m+1)) x = ms nu (fun y => (ka m y,FG.ph (m+1) y)) x := by
    unfold ms; congr 1; ext y
    simp only [mem_ofPred_eq,kz_succ,List.append_singleton_inj,Prod.mk_inj,ka]
  have b' : ms nu (fun y => (JJ m y,kz (m+1) y)) x = ms nu (fun y => ((JJ m y,ka m y),FG.ph (m+1) y)) x := by
    unfold ms; congr 1; ext y
    simp only [mem_ofPred_eq,kz_succ,List.append_singleton_inj,Prod.mk_inj,ka,and_assoc]
  rw [a',b',a,b,div_div_div_cancel_right₀ two_ne_zero]

/-- The same conditional entropy one row higher. -/
lemma Hc_row (m : ℕ) : Hc nu (fun x => JJ m (DD x)) (fun x => ka m (DD x)) = Hc nu (JJ m) (ka m) := by
  have ik (x : ℤ → Bool) : ka m (cpl x) = ka m x := by rw [ka,ka,DD_cpl]
  have r {ι : Type} {c : (ℤ → Bool) → ι} (hc : ∀ i, MeasurableSet {y | c y = i}) (i : ∀ x, c (cpl x) = c x)
      (x : ℤ → Bool) : ms nu (fun y => c (DD y)) x = ms nu c (DD x) :=
    row_inv (hc (c (DD x))) (by ext y; simp only [mem_preimage,mem_ofPred_eq,i])
  have fp := (fm_J m).pair (fm_ka m)
  have ip (x : ℤ → Bool) : (JJ m (cpl x),ka m (cpl x)) = (JJ m x,ka m x) := by rw [JJ_cpl,ik]
  have e (x : ℤ → Bool) : -Real.log (ms nu (fun y => (JJ m (DD y),ka m (DD y))) x/ms nu (fun y => ka m (DD y)) x) =
      -Real.log (ms nu (fun y => (JJ m y,ka m y)) (DD x)/ms nu (ka m) (DD x)) := by
    rw [r (fm_ka m).meas ik,r fp.meas ip]
  unfold Hc
  simp only [e]
  let T (p : Bool × List Bool) : ℝ :=
    -Real.log (nu.real {y | (JJ m y,ka m y) = p}/nu.real {y | ka m y = p.2})
  exact mean_inv (F := fun x => T (JJ m x,ka m x)) (fp.measurable T) (fp.integrable T)
    fun x => by rw [ip]

/-- **(2.2)**: G_h does not increase. -/
theorem increments (m : ℕ) : el (m+2)-el (m+1) ≤ el (m+1)-el m := by
  have a := Hc_JJ nu_mem m
  have b := Hc_JJ nu_mem (m+1)
  change _ = el (m+1)-el m at a
  change _ = el (m+2)-el (m+1) at b
  rw [← a,← b,Hc_drop m,← Hc_row m]
  have fd : Fm fun x => FG.ph (m+2) x := by
    have := (fm_kz (m+2)).comp fun v => v.getLastD false
    refine ⟨toFinite _,fun i => ?_⟩
    have k := this.meas i
    simp only [kz_succ,List.getLastD_concat] at k; exact k
  have f1 : Fm fun x => JJ m (DD x) := by
    refine ⟨toFinite _,fun i => measurable_DD ((fm_J m).meas i)⟩
  have f2 : Fm fun x => ka m (DD x) := by
    refine ⟨(fm_ka m).fin.subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩),fun i => measurable_DD ((fm_ka m).meas i)⟩
  have f3 : Fm fun x => FG.ph (m+1) (DD x) := by
    have := (fm_kz (m+1)).comp fun v => v.getLastD false
    refine ⟨toFinite _,fun i => ?_⟩
    have k := this.meas i
    simp only [kz_succ,List.getLastD_concat] at k; exact measurable_DD k
  have := Hc_mono (μ := nu) f1 f2 (f3.pair fd)
  refine le_trans (le_of_eq ?_) this
  unfold Hc
  congr 1; funext x
  have q (y : ℤ → Bool) : kz (m+2) y = kz (m+2) x ↔ (ka m (DD y),FG.ph (m+1) (DD y),FG.ph (m+2) y) =
      (ka m (DD x),FG.ph (m+1) (DD x),FG.ph (m+2) x) := by
    simp only [kz_succ,List.append_singleton_inj,Prod.mk_inj,ka,and_assoc]
  have j (y : ℤ → Bool) : JJ (m+1) y = JJ m (DD y) := rfl
  congr 3
  · unfold ms; congr 1; ext y
    simp only [mem_ofPred_eq,Prod.mk_inj (a₁ := JJ m (DD y)),q,j]
  · unfold ms; congr 1; ext y; exact q y

/-- ℓ_h − ℓ_{h−1} ≥ g (in nats: gam). -/
theorem increment_ge (m : ℕ) : gam ≤ el (m+1)-el m := by
  by_contra q
  push Not at q
  have anti : Antitone fun m => el (m+1)-el m := antitone_nat_of_succ_le increments
  have b (j : ℕ) : el (m+j) ≤ el m+j*(el (m+1)-el m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := anti (Nat.le_add_right m j)
      simp only at this
      rw [← add_assoc]; push_cast; linarith
  have t : Tendsto (fun h : ℕ => (el m+h*(el (m+1)-el m))/h) atTop (𝓝 (el (m+1)-el m)) := by
    have : Tendsto (fun h : ℕ => el m/h+(el (m+1)-el m)) atTop (𝓝 (0+(el (m+1)-el m))) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add_const _
    rw [zero_add] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun h h0 => ?_)
    have : (h:ℝ) ≠ 0 := by positivity
    field_simp
  have g : Tendsto (fun h : ℕ => el h/h) atTop (𝓝 gam) := growth_mean
  refine absurd (le_of_tendsto_of_tendsto g t ((eventually_ge_atTop m).mono fun h h1 => ?_)) (not_le.2 q)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg h)
  have := b (h-m)
  rw [Nat.add_sub_cancel' h1] at this
  have p : 0 ≤ el (m+1)-el m := by
    rw [← show Hc nu (JJ m) (kz (m+1)) = el (m+1)-el m from Hc_JJ nu_mem m]; exact Sr.Hc_nonneg
  have c : ((h-m : ℕ):ℝ) ≤ h := by exact_mod_cast Nat.sub_le h m
  nlinarith

/-- **(2.2)**: ℓ_{n+d} − ℓ_d ≥ n·g. -/
theorem el_add (n d : ℕ) : n*gam ≤ el (n+d)-el d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := increment_ge (n+d)
    rw [show n+1+d = n+d+1 by omega]; push_cast; linarith

/-- r_n = ℓ_n − n·g. -/
noncomputable def rem (n : ℕ) : ℝ := el n-n*gam
lemma rem_nonneg (n : ℕ) : 0 ≤ rem n := by
  have := el_add n 0
  rw [add_zero,el_zero,sub_zero] at this; exact sub_nonneg.2 this
/-- **(2.2)**: ℓ_n − n·g = o(n). -/
theorem rem_small : Tendsto (fun n : ℕ => rem n/n) atTop (𝓝 0) := by
  have g : Tendsto (fun h : ℕ => el h/h-gam) atTop (𝓝 (gam-gam)) := growth_mean.sub_const _
  rw [sub_self] at g
  refine g.congr' ((eventually_gt_atTop 0).mono fun n h0 => ?_)
  have : (n:ℝ) ≠ 0 := by positivity
  unfold rem; field_simp

/-! ### (1.1), the bound by hand -/
lemma phi_le {u : ℝ} (h : |u| ≤ 156/10000) :
    (1+u)*Real.log (1+u)+(1-u)*Real.log (1-u) ≤ 2*(1218/10^7) := by
  have h2 := abs_le.1 h
  have a := Real.abs_log_sub_add_sum_range_le (x := u) (by linarith) 3
  have b := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 3
  rw [abs_neg] at b
  have p := abs_nonneg u
  have e : |u|^(3+1)/(1-|u|) ≤ 602/10^10 := by
    rw [div_le_iff₀ (by linarith)]
    have : |u|^4 ≤ (156/10000)^4 := pow_le_pow_left₀ p h 4
    norm_num at this ⊢; linarith
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,sub_neg_eq_add] at a b
  norm_num at a b e
  have a := (abs_le.1 a).2
  have b := (abs_le.1 b).2
  have s : u^2 ≤ (156/10000)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ p h 2
  have A : Real.log (1-u) ≤ -(u+u^2/2+u^3/3)+602/10^10 := by norm_num; linarith
  have B : Real.log (1+u) ≤ -(-u+u^2/2-u^3/3)+602/10^10 := by
    norm_num; norm_num [neg_pow] at b; linarith
  have A' := mul_le_mul_of_nonneg_left A (show 0 ≤ 1-u by linarith)
  have B' := mul_le_mul_of_nonneg_left B (show 0 ≤ 1+u by linarith)
  have q : u^4 ≤ (156/10000)^2*(156/10000)^2 := by nlinarith [sq_nonneg u]
  nlinarith

/-- δ < 1.218·10⁻⁴, by hand. -/
theorem dl_hand : Sr.dl ≤ 1218/10^7 := by
  have sm (η : Law) (g : Gd η) : |Dk.uu η| ≤ 156/10000 := by
    have := band_freq g
    unfold Dk.uu mb
    exact abs_le.2 ⟨by linarith,by linarith⟩
  let f (η : Law) : ℝ := (1+Dk.uu η)*Real.log (1+Dk.uu η)
  have nf : Nice f := by
    refine ⟨(measurable_const.add nice_uu.1).mul (measurable_const.add nice_uu.1).log,2,fun η g => ?_⟩
    have a := abs_le.1 (sm η g)
    rw [abs_mul]
    have c := Real.log_le_sub_one_of_pos (show 0 < 1+Dk.uu η by linarith)
    have d := Real.one_sub_inv_le_log_of_pos (show 0 < 1+Dk.uu η by linarith)
    have e : (1+Dk.uu η)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by linarith) (by linarith)
    have f : |Real.log (1+Dk.uu η)| ≤ 1 := abs_le.2 ⟨by linarith,by linarith⟩
    have g : |1+Dk.uu η| ≤ 2 := abs_le.2 ⟨by linarith,by linarith⟩
    nlinarith [abs_nonneg (Real.log (1+Dk.uu η)),abs_nonneg (1+Dk.uu η)]
  have nf' : Nice fun η => f (η.map cpl) :=
    ⟨nf.1.comp (Measure.measurable_map _ measurable_cpl'),nf.2.imp fun C h η g => h _ g.cpl⟩
  have s : 2*Sr.dl = Ex fun η => f η+f (η.map cpl) := by
    rw [ex_add nf nf',ex_cpl nf.1,Sr.dl,gam_excess]; ring
  have t : (Ex fun η => f η+f (η.map cpl)) ≤ Ex fun _ => 2*(1218/10^7) := by
    refine ex_mono (nf.add nf') (.con _) (kp_good.mono fun ω g => ?_)
    have e : Dk.uu ((Kp ω).map cpl) = -Dk.uu (Kp ω) := by unfold Dk.uu; rw [mb_cpl g.1]; ring
    have := phi_le (sm _ g)
    simp only [f]; rw [e]; simpa only [sub_eq_add_neg] using this
  rw [ex_con] at t; linarith

/-- **(1.1) by hand**: D < 1.76·10⁻⁴, in bits. -/
theorem D_hand : Sr.dl/Real.log 2 < 1.76/10^4 := by
  have := dl_hand
  have l := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  norm_num at this l ⊢; linarith

end Kol.Es
#print axioms Kol.Es.el_add
#print axioms Kol.Es.rem_small
#print axioms Kol.Es.mean_row
#print axioms Kol.Es.D_hand
