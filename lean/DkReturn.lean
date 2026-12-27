import DkVisitLp
import DkAsym
import Foundations.Dynamics.Ergodic.Kac

/-! dekking-law, Section 8: return times of windows and addresses, Lemma 8.2 and Theorem 8.1. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η ξ μ : Law} {A B : Set (ℤ → Bool)}

/-- The first t ≥ 1 with S^t x ∈ A (0 if there is none). -/
noncomputable def ret (A : Set (ℤ → Bool)) (x : ℤ → Bool) : ℕ := (returnTime (zsh 1) A x).toNat

lemma iter_zsh (n : ℕ) (x : ℤ → Bool) : (zsh 1)^[n] x = zsh n x := congrFun (zsh_one_iterate n) x

lemma ret_le {t : ℕ} (h : 1 ≤ t) (m : zsh t x ∈ A) : ret A x ≤ t := by
  refine ENat.toNat_le_of_le_natCast ?_
  exact iInf₂_le (f := fun (n : ℕ) (_ : 0 < n ∧ (zsh 1)^[n] x ∈ A) => (n:ℕ∞)) t ⟨h,by rwa [iter_zsh]⟩

lemma ret_spec (h : ∃ t : ℕ, 1 ≤ t ∧ zsh t x ∈ A) : 1 ≤ ret A x ∧ zsh (ret A x) x ∈ A := by
  obtain ⟨t,t1,m⟩ := h
  have n : returnTime (zsh 1) A x ≠ ⊤ := fun e => by
    have := (returnTime_eq_top_iff).1 e (t-1)
    rw [Nat.sub_add_cancel t1,iter_zsh] at this
    exact this m
  have o := one_le_returnTime (f := zsh 1) (A := A) (x := x)
  have e : returnTime (zsh 1) A x = (ret A x:ℕ∞) := (ENat.natCast_toNat n).symm
  rw [e] at o
  have o : 1 ≤ ret A x := by exact_mod_cast o
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le' o
  rw [hm] at e
  have := (returnTime_eq_succ_iff.1 e).2
  rw [iter_zsh] at this
  exact ⟨o,hm ▸ this⟩

lemma ret_anti (h : A ⊆ B) (e : ∃ t : ℕ, 1 ≤ t ∧ zsh t x ∈ A) : ret B x ≤ ret A x :=
  ret_le (ret_spec e).1 (h (ret_spec e).2)

lemma measurable_ret (hA : MeasurableSet A) : Measurable (ret A) :=
  (measurable_of_countable ENat.toNat).comp (measurable_returnTime (measurable_zsh 1) hA)

section Labels
variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] {c : (ℤ → Bool) → ι}

lemma measurable_ret_label [Countable ι] (hc : Measurable c) : Measurable fun x => ret {y | c y = c x} x := by
  have gen (F : ι → (ℤ → Bool) → ℕ) (h : ∀ v, Measurable (F v)) : Measurable fun x => F (c x) x :=
    (measurable_from_prod_countable_right (f := fun q : ι × (ℤ → Bool) => F q.1 q.2) h).comp (hc.prodMk measurable_id)
  exact gen (fun v => ret {y | c y = v}) fun v => measurable_ret (hc (measurableSet_singleton v))

/-- Poincaré: almost every point returns to its own label. -/
lemma returns [Countable ι] (hη : η ∈ MX) (hc : Measurable c) :
    ∀ᵐ x ∂η, ∃ t : ℕ, 1 ≤ t ∧ zsh t x ∈ {y | c y = c x} := by
  have := MX.prob hη
  have a : ∀ᵐ x ∂η, ∀ v, x ∈ {y | c y = v} → returnTime (zsh 1) {y | c y = v} x < ⊤ :=
    ae_all_iff.2 fun v => ae_returnTime_lt_top hη.2.1 (hc (measurableSet_singleton v))
  filter_upwards [a] with x a
  have := (a (c x) rfl).ne
  rw [ne_eq,returnTime_eq_top_iff] at this
  push Not at this
  obtain ⟨j,hj⟩ := this
  rw [iter_zsh] at hj
  exact ⟨j+1,by omega,hj⟩

/-- Markov's inequality in Kac's lemma. -/
lemma kac_markov (hη : η ∈ MX) (hA : MeasurableSet A) {s : ℝ} (hs : 0 < s) :
    s*η.real (A ∩ {x | s < ret A x}) ≤ 1 := by
  have := MX.prob hη
  have m : Measurable fun x => ((returnTime (zsh 1) A x : ℕ∞) : ENNReal) :=
    (measurable_of_countable _).comp (measurable_returnTime (measurable_zsh 1) hA)
  have k := lintegral_returnTime hη.2.1 hA
  have a := mul_meas_ge_le_lintegral (μ := η.restrict A) m (ENNReal.ofReal s)
  rw [k] at a
  have a := a.trans prob_le_one
  rw [Measure.restrict_apply (measurableSet_le measurable_const m)] at a
  have b : ENNReal.ofReal s*η (A ∩ {x | s < ret A x}) ≤ 1 := by
    refine le_trans (mul_le_mul_right (measure_mono ?_) _) a
    rintro x ⟨h1,h2⟩
    refine ⟨?_,h1⟩
    have h2 : s < ret A x := h2
    calc ENNReal.ofReal s ≤ ENNReal.ofReal (ret A x) := ENNReal.ofReal_le_ofReal h2.le
      _ = ((ret A x : ℕ∞) : ENNReal) := by rw [ENNReal.ofReal_natCast]; rfl
      _ ≤ _ := ENat.toENNReal_le.2 (ENat.natCast_toNat_le_self _)
  have := ENNReal.toReal_mono ENNReal.one_ne_top b
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hs.le,ENNReal.toReal_one] at this

/-- The return time to the label of x is rarely much longer than one over the mass of the label. -/
theorem ret_tail [Fintype ι] (hη : η ∈ MX) (hc : Measurable c) {M : ℝ} (hM : 0 < M) :
    η.real {x | M/η.real {y | c y = c x} < ret {y | c y = c x} x} ≤ 1/M := by
  classical
  have := MX.prob hη
  let E : ι → Set (ℤ → Bool) := fun v => {y | c y = v} ∩ {x | M/η.real {y | c y = v} < ret {y | c y = v} x}
  have sub : {x | M/η.real {y | c y = c x} < ret {y | c y = c x} x} ⊆ ⋃ v ∈ (Finset.univ : Finset ι), E v :=
    fun x hx => mem_iUnion₂.2 ⟨c x,Finset.mem_univ _,rfl,hx⟩
  have one : ∑ v, η.real {y | c y = v} = 1 := by
    have := sum_measureReal_preimage_singleton (μ := η) (f := c) Finset.univ
      (fun v _ => hc (measurableSet_singleton v)) 
    simp only [Finset.coe_univ,preimage_univ,probReal_univ] at this
    exact this
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc ∑ v, η.real (E v) ≤ ∑ v, η.real {y | c y = v}*(1/M) := Finset.sum_le_sum fun v _ => ?_
    _ = 1/M := by rw [← Finset.sum_mul,one,one_mul]
  rcases (measureReal_nonneg (μ := η) (s := {y | c y = v})).eq_or_lt with z | z
  · rw [← z,zero_mul,z]
    exact measureReal_mono inter_subset_left (measure_ne_top _ _)
  · have := kac_markov hη (hc (measurableSet_singleton v)) (div_pos hM z)
    change M/η.real {y | c y = v}*η.real (E v) ≤ 1 at this
    rw [div_mul_eq_mul_div,div_le_one z] at this
    rw [mul_one_div,le_div_iff₀ hM]; linarith
end Labels

/-! ### Lemma 8.2 -/
/-- The first letter and the h-address. -/
noncomputable def lab (h : ℕ) (x : ℤ → Bool) : Bool × (Fin h → Fin 3) := (x 0,addr h x)
lemma measurable_lab (h : ℕ) : Measurable (lab h) := (measurable_pi_apply _).prodMk (measurable_addr h)
/-- The first return time of the h-address. -/
noncomputable def Th (h : ℕ) (x : ℤ → Bool) : ℕ := ret {y | lab h y = lab h x} x
/-- The first return time of the window x_{-n}…x_n. -/
noncomputable def tn (n : ℕ) (x : ℤ → Bool) : ℕ := ret (Win x (-(n:ℤ)) n) x
lemma lab_iff {h : ℕ} : lab h y = lab h x ↔ y 0 = x 0 ∧ addr h y = addr h x := Prod.mk_inj
lemma lab_set (h : ℕ) (x : ℤ → Bool) : {y | lab h y = lab h x} = at0 (x 0) ∩ Ac h x := by
  ext y; exact lab_iff
/-- The h-address of x returns. -/
def Rt (h : ℕ) (x : ℤ → Bool) : Prop := ∃ t : ℕ, 1 ≤ t ∧ zsh t x ∈ {y | lab h y = lab h x}
lemma lab_mono {h k : ℕ} (hk : h ≤ k) (e : lab k y = lab k x) : lab h y = lab h x :=
  lab_iff.2 ⟨(lab_iff.1 e).1,addr_mono hk (lab_iff.1 e).2⟩
lemma Rt.mono {h k : ℕ} (hk : h ≤ k) (r : Rt k x) : Rt h x := r.imp fun _ a => ⟨a.1,lab_mono hk a.2⟩
lemma Th_mono {h k : ℕ} (hk : h ≤ k) (r : Rt k x) : Th h x ≤ Th k x := ret_anti (fun _ => lab_mono hk) r
lemma rt_ae (hη : η ∈ MX) : ∀ᵐ x ∂η, ∀ h, Rt h x := ae_all_iff.2 fun h => returns hη (measurable_lab h)
lemma measurable_Th (h : ℕ) : Measurable (Th h) := measurable_ret_label (measurable_lab h)

/-- Two sites with the same address lie in different tiles. -/
lemma apart (h : ℕ) (hx : x ∈ Xs) {t : ℕ} (t1 : 1 ≤ t) (e : lab h (zsh t x) = lab h x) :
    th h x-tl h x ≤ t := by
  have hz := zsh_mem_Xs hx t
  obtain ⟨k1,k2,-⟩ := addr_eq h hz hx (lab_iff.1 e).2
  have b := tl_nonpos_th_pos h hx
  by_contra! n
  have a1 := (tile_zsh h hx (z := t+tl h x) ⟨by omega,by omega⟩).1
  have a2 := (tile_zsh h hz (z := tl h x) ⟨by omega,by omega⟩).1
  rw [zsh_zsh,k1] at a2
  rw [show (t:ℤ)+tl h x = tl h x+t by ring] at a1
  omega

/-- **Lemma 8.2(a).** -/
theorem lemma_82a (h : ℕ) (hx : x ∈ Xs) (r : Rt h x) : ln h x ≤ Th h x := by
  have a := apart h hx (ret_spec r).1 (ret_spec r).2
  have b := ln_int h hx
  rw [ln_eq h hx]
  exact_mod_cast b ▸ a

/-- A return of the (h+1)-address of x is a return of the h-address of its derivative. -/
lemma derive_return (h : ℕ) (hx : x ∈ Xs) {t : ℕ} (t1 : 1 ≤ t) (e : lab (h+1) (zsh t x) = lab (h+1) x) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ t ∧ lab h (zsh k (DD x)) = lab h (DD x) := by
  have hN := noTri_of_mem_Xs hx
  have hz := zsh_mem_Xs hx t
  obtain ⟨k,hk⟩ := exists_inRun hN t
  have D := hk.DD_eq hN
  have a := apart 1 hx t1 (lab_mono (by omega) e)
  have e2 := (lab_iff.1 e).2
  have t0 : tl 1 x = st x := by
    change st x+rs (hd x) 0 = _
    rw [rs_zero,add_zero]
  have t1' : th 1 x = st x+rs (hd x) 1 := rfl
  have sm := strictMono_rs (noTri_hd hN) (isRS_hd hN)
  have z := (inRun_zero hN).2
  have s0 := (tl_nonpos_th_pos 1 hx).1
  obtain ⟨h1,h2⟩ := hk
  rw [zero_add] at z
  have k1 : 1 ≤ k := by
    by_contra! n
    have := sm.monotone (show k+1 ≤ 1 by omega)
    omega
  have grow (m : ℕ) : rs (hd x) 1+m ≤ rs (hd x) (1+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := sm (show (1:ℤ)+m < 1+(m+1:ℕ) by push_cast; omega)
      push_cast at this ⊢; omega
  obtain ⟨m,hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k-1 by omega)
  have g := grow m
  have hm' : k = 1+(m:ℤ) := by omega
  rw [← hm'] at g
  refine ⟨m+1,by omega,by omega,?_⟩
  rw [show ((m+1:ℕ):ℤ) = k by push_cast; omega,← D]
  refine lab_iff.2 ⟨?_,funext fun i => congrFun e2 i.succ⟩
  rw [(dig_spec hz).2,(dig_spec hx).2]
  exact congrArg _ (congrFun e2 0)

lemma derive_Th (h : ℕ) (hx : x ∈ Xs) (r : Rt (h+1) x) : Rt h (DD x) ∧ Th h (DD x) ≤ Th (h+1) x := by
  obtain ⟨k,k1,k2,e⟩ := derive_return h hx (ret_spec r).1 (ret_spec r).2
  exact ⟨⟨k,k1,e⟩,(ret_le k1 e).trans k2⟩

/-- **Lemma 8.2(b).** -/
theorem lemma_82b (h r : ℕ) : ∀ {x : ℤ → Bool}, x ∈ Xs → Rt (h+r) x →
    Rt h (DD^[r] x) ∧ Th h (DD^[r] x) ≤ Th (h+r) x := by
  induction r with
  | zero => intro x _ a; exact ⟨a,le_rfl⟩
  | succ r ih =>
    intro x hx a
    obtain ⟨b,c⟩ := derive_Th (h+r) hx a
    obtain ⟨d,e⟩ := ih (DD_mem_Xs hx) b
    exact ⟨d,e.trans c⟩

/-! ### Theorem 8.1 -/
/-- (1/h) log T_h. -/
noncomputable def vv (h : ℕ) (x : ℤ → Bool) : ℝ := Real.log (Th h x)/h
lemma measurable_vv (h : ℕ) : Measurable (vv h) :=
  ((measurable_of_countable (fun n : ℕ => Real.log n)).comp (measurable_Th h)).div_const _

lemma Th_tail (h : ℕ) (h1 : 1 ≤ h) :
    nu.real {x | (h:ℝ)^2/qq (Kp x) h x < Th h x} ≤ 1/(h:ℝ)^2 := by
  refine nu_le (measurableSet_lt ((measurable_qq h).const_div _)
    ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp (measurable_Th h))) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have := MX.prob g.1
  have h0 : (0:ℝ) < h := by exact_mod_cast h1
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (ret_tail (η := Kp ω) g.1 (measurable_lab h) (by positivity : 0 < (h:ℝ)^2))
  filter_upwards [s] with x s a
  have a : (h:ℝ)^2/qq (Kp x) h x < Th h x := a
  change (h:ℝ)^2/(Kp ω).real {y | lab h y = lab h x} < Th h x
  rw [lab_set,← s]; exact a

theorem Th_upper : ∀ᵐ x ∂nu, ∀ᶠ h : ℕ in atTop, (Th h x:ℝ) ≤ (h:ℝ)^2/qq (Kp x) h x := by
  have s : Summable fun h : ℕ => nu.real {x | (h:ℝ)^2/qq (Kp x) h x < Th h x} := by
    refine .of_norm_bounded_eventually_nat (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with h h1
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact Th_tail h h1
  have t : ∑' h : ℕ, nu {x | (h:ℝ)^2/qq (Kp x) h x < Th h x} ≠ ⊤ := by
    have := s.tsum_ofReal_ne_top
    simpa only [ofReal_measureReal (measure_ne_top nu _)] using this
  filter_upwards [ae_eventually_notMem t] with x a
  exact a.mono fun h b => not_lt.1 b

lemma logdiv : Tendsto (fun h : ℕ => 2*Real.log h/h) atTop (𝓝 0) := by
  have := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  rw [mul_zero] at this
  exact this.congr fun h => by simp only [Function.comp,id]; ring

/-- Everything needed about one point x. -/
structure Pt (x : ℤ → Bool) : Prop where
  mem : x ∈ Xs
  ret : ∀ h, Rt h x
  low : ∀ e, 0 < e → ∀ᶠ h in atTop, gam-e < vv h x
  up : ∀ e, 0 < e → ∀ᶠ h in atTop, vv h x < aa+e

theorem pt_ae : ∀ᵐ x ∂nu, Pt x := by
  have P : ∀ᵐ x ∂nu, ∀ h, 0 < qq (Kp x) h x := by
    refine ae_comp (by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun h => measurableSet_lt measurable_const (measurable_qq h)) ?_
    filter_upwards [good_ae] with ω a
    filter_upwards [a] with x a
    exact (a 0).2.2.2
  filter_upwards [ae_Xs nu_mem,rt_ae nu_mem,growth,theorem_71,Th_upper,P] with x hx r g t u p
  refine ⟨hx,r,fun e he => ?_,fun e he => ?_⟩
  · filter_upwards [(LS_of_tendsto g).2.1 e he,eventually_ge_atTop 1] with h a h1
    refine a.trans_le (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact Real.log_le_log (ln_pos h hx) (lemma_82a h hx (r h))
  · have l := logdiv.add t
    rw [zero_add] at l
    filter_upwards [(LS_of_tendsto l).1.1 e he,u,eventually_ge_atTop 1] with h a b h1
    have h0 : (0:ℝ) < h := by exact_mod_cast h1
    have T0 : (0:ℝ) < Th h x := by exact_mod_cast (ret_spec (r h)).1
    refine lt_of_le_of_lt ?_ a
    rw [vv,← add_div]
    refine div_le_div_of_nonneg_right ?_ h0.le
    have := Real.log_le_log T0 b
    rwa [Real.log_div (by positivity) (p h).ne',Real.log_pow,sub_eq_add_neg] at this

lemma np_of {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ x ∂np, p x := np_ac.ae_le h
lemma ae_DD {p : (ℤ → Bool) → Prop} (h : ∀ᵐ x ∂nu, p x) : ∀ᵐ x ∂nu, p (DD x) :=
  ae_of_ae_map measurable_DD.aemeasurable (np_ac.ae_le h)

/-- A bounded function that does not increase along DD is constant. -/
theorem const_of_le {f : (ℤ → Bool) → ℝ} (mf : Measurable f) {C : ℝ} (b : ∀ᵐ x ∂nu, |f x| ≤ C)
    (h : ∀ᵐ x ∂nu, f (DD x) ≤ f x) : ∃ c, ∀ᵐ x ∂nu, f x = c := by
  have pn := np_mp
  have i : Integrable f np := .of_bound mf.aestronglyMeasurable C (np_of b)
  have i' : Integrable (f ∘ DD) np := (pn.integrable_comp mf.aestronglyMeasurable).2 i
  have z : ∫ x, (f x-f (DD x)) ∂np = 0 := by
    have e : ∫ x, f (DD x) ∂np = ∫ x, f x ∂np := by
      have := integral_map (μ := np) measurable_DD.aemeasurable (f := f) mf.aestronglyMeasurable
      rw [pn.map_eq] at this; exact this.symm
    exact (integral_sub i i').trans (by change _-∫ x, f (DD x) ∂np = 0; rw [e,sub_self])
  have n : 0 ≤ᵐ[np] fun x => f x-f (DD x) := (np_of h).mono fun x a => sub_nonneg.2 a
  have k := (integral_eq_zero_iff_of_nonneg_ae n (i.sub i')).1 z
  obtain ⟨c,hc⟩ := np_ergodic.ae_eq_const_of_ae_eq_comp_ae mf.aestronglyMeasurable
    (k.mono fun x a => (sub_eq_zero.1 a).symm)
  exact ⟨c,(np_ae (measurableSet_eq_fun mf measurable_const)).1 hc⟩

lemma vv_DD (hx : x ∈ Xs) (r : ∀ h, Rt h x) {c e : ℝ} (he : 0 < e) :
    ∀ᶠ h : ℕ in atTop, vv (h+1) x < c+e/2 → vv h (DD x) < c+e := by
  have l : ∀ᶠ h : ℕ in atTop, 2*(c+e/2)/e < h := tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [l,eventually_ge_atTop 1] with h l h1 a
  have h0 : (0:ℝ) < h := by exact_mod_cast h1
  have d := (derive_Th h hx (r _))
  have T0 : (0:ℝ) < Th h (DD x) := by exact_mod_cast (ret_spec d.1).1
  have q : Real.log (Th h (DD x)) ≤ Real.log (Th (h+1) x) := Real.log_le_log T0 (by exact_mod_cast d.2)
  rw [vv,div_lt_iff₀ (by positivity)] at a
  rw [vv,div_lt_iff₀ h0]
  rw [div_lt_iff₀ he] at l
  push_cast at a
  nlinarith

theorem sup_const : ∃ c, ∀ᵐ x ∂nu, LS (fun h => vv h x) c := by
  have L : ∀ᵐ x ∂nu, LS (fun h => vv h x) (limsup (fun h => vv h x) atTop) := pt_ae.mono fun x p =>
    LS.of ⟨_,(p.up 1 one_pos).mono fun _ a => a.le⟩ ⟨_,((p.low 1 one_pos).mono fun _ a => a.le).frequently⟩
  obtain ⟨c,hc⟩ := const_of_le (f := fun x => limsup (fun h => vv h x) atTop) (C := aa)
    (Measurable.limsup measurable_vv)
    (by
      filter_upwards [L,pt_ae] with x l p
      have a := l.le_of p.up
      have b := l.ge_of fun e he => (p.low e he).frequently
      rw [abs_of_nonneg (gam_pos.le.trans b)]; exact a)
    (by
      filter_upwards [L,ae_DD L,pt_ae] with x l l' p
      refine l'.le_of fun e he => ?_
      filter_upwards [vv_DD p.mem p.ret he,(tendsto_add_atTop_nat 1).eventually (l.1 (e/2) (by linarith))] with h a b
      exact a b)
  exact ⟨c,by filter_upwards [hc,L] with x a b; rwa [a] at b⟩

theorem inf_const : ∃ c, ∀ᵐ x ∂nu, LI (fun h => vv h x) c := by
  have L : ∀ᵐ x ∂nu, LI (fun h => vv h x) (-limsup (fun h => -vv h x) atTop) := pt_ae.mono fun x p => by
    rw [LI_neg,neg_neg]
    exact LS.of ⟨-(gam-1),(p.low 1 one_pos).mono fun _ a => neg_le_neg a.le⟩
      ⟨-(aa+1),((p.up 1 one_pos).mono fun _ a => neg_le_neg a.le).frequently⟩
  obtain ⟨c,hc⟩ := const_of_le (f := fun x => -limsup (fun h => -vv h x) atTop) (C := aa)
    (Measurable.limsup fun h => (measurable_vv h).neg).neg
    (by
      filter_upwards [L,pt_ae] with x l p
      have a := l.le_of fun e he => (p.up e he).frequently
      have b := l.ge_of p.low
      rw [abs_of_nonneg (gam_pos.le.trans b)]; exact a)
    (by
      filter_upwards [L,ae_DD L,pt_ae] with x l l' p
      refine l'.le_of fun e he => ?_
      have f : ∃ᶠ h : ℕ in atTop, vv (h+1) x < -limsup (fun h => -vv h x) atTop+e/2 := by
        have q := l.2 (e/2) (by linarith)
        generalize -limsup (fun h => -vv h x) atTop+e/2 = C at q ⊢
        exact (frequently_map (m := fun h => h+1) (f := atTop) (P := fun h => vv h x < C)).1
          (by rw [map_add_atTop_eq_nat 1]; exact q)
      exact (f.and_eventually (vv_DD p.mem p.ret he)).mono fun h a => a.2 a.1)
  exact ⟨c,by filter_upwards [hc,L] with x a b; rwa [a] at b⟩

/-- The upper and lower return exponents χ₊ and χ₋. -/
noncomputable def chip : ℝ := sup_const.choose/gam
noncomputable def chim : ℝ := inf_const.choose/gam
lemma chip_spec : ∀ᵐ x ∂nu, LS (fun h => vv h x) (gam*chip) := by
  rw [chip,mul_div_cancel₀ _ gam_pos.ne']; exact sup_const.choose_spec
lemma chim_spec : ∀ᵐ x ∂nu, LI (fun h => vv h x) (gam*chim) := by
  rw [chim,mul_div_cancel₀ _ gam_pos.ne']; exact inf_const.choose_spec

lemma win_returns : ∀ᵐ x ∂nu, ∀ n : ℕ, ∃ t : ℕ, 1 ≤ t ∧ zsh t x ∈ Win x (-(n:ℤ)) n := by
  refine ae_all_iff.2 fun n => ?_
  have e1 : -(n:ℤ)+((2*n:ℕ):ℤ) = n := by push_cast; ring
  filter_upwards [returns nu_mem (measurable_cf (-(n:ℤ)) (2*n))] with x a
  have w := Win_cf x (-(n:ℤ)) (2*n)
  rw [e1] at w
  rw [w]; exact a

theorem scale_ae : ∀ᵐ x ∂nu, Scale (fun h => Real.log (Th h x)) (fun n => Real.log (tn n x)) gam := by
  filter_upwards [theorem_61b,pt_ae,win_returns] with x w p r
  have T0 (h : ℕ) : (0:ℝ) < Th h x := by exact_mod_cast (ret_spec (p.ret h)).1
  refine ⟨gam_pos,fun h k hk => Real.log_le_log (T0 h) (by exact_mod_cast Th_mono hk (p.ret k)),
    fun n => Real.log_natCast_nonneg _,fun ε e0 e1 => ?_⟩
  filter_upwards [w ε e0 e1] with n a
  have s := ret_spec (r n)
  have t0 : (0:ℝ) < tn n x := by exact_mod_cast s.1
  have ad (h : ℕ) {t : ℕ} (e : zsh t x ∈ {y | lab h y = lab h x}) : zsh t x ∈ Ad h x :=
    ⟨zsh_mem_Xs p.mem t,(lab_iff.1 e).1,(lab_iff.1 e).2⟩
  constructor
  · refine Real.log_le_log (T0 _) (Nat.cast_le.2 (ret_le s.1 ?_))
    exact lab_iff.2 (a.2 ⟨s.2,zsh_mem_Xs p.mem _⟩).2
  · refine Real.log_le_log t0 (Nat.cast_le.2 (ret_le (ret_spec (p.ret _)).1 ?_))
    exact (a.1 (ad _ (ret_spec (p.ret _)).2)).1

/-- **Theorem 8.1(a),(b).** -/
theorem theorem_81 : (∀ᵐ x ∂nu, LS (fun h => Real.log (Th h x)/h) (gam*chip) ∧
      LI (fun h => Real.log (Th h x)/h) (gam*chim) ∧
      LS (fun n => Real.log (tn n x)/Real.log n) chip ∧ LI (fun n => Real.log (tn n x)/Real.log n) chim) ∧
    1 ≤ chim ∧ chim ≤ chip ∧ chip ≤ 1+bal*Real.log 2/gam := by
  have g0 := gam_pos
  have B : 1 ≤ chim ∧ chim ≤ chip ∧ chip ≤ 1+bal*Real.log 2/gam := by
    obtain ⟨x,p,s,i⟩ := (pt_ae.and (chip_spec.and chim_spec)).exists
    have a := i.ge_of p.low
    have b := i.le_LS s
    have c := s.le_of p.up
    refine ⟨by nlinarith,le_of_mul_le_mul_left b g0,?_⟩
    rw [← kap_eq,kap,le_div_iff₀ g0,mul_comm]; exact c
  refine ⟨?_,B⟩
  filter_upwards [scale_ae,chip_spec,chim_spec] with x sc s i
  have a := sc.sup (mul_nonneg g0.le (by linarith [B.1,B.2.1])) s
  have b := sc.inf (mul_nonneg g0.le (by linarith [B.1])) i
  rw [mul_div_cancel_left₀ _ g0.ne'] at a b
  exact ⟨s,i,a,b⟩

/-- If 𝔟 > 0 there is an ergodic law on X that is invariant under C, and it gives both letters frequency ½. -/
theorem balanced_exists (h : 0 < bal) : ∃ η, Gd η ∧ η.map cpl = η ∧ freq η = 1/2 := by
  have n : nu {ω | (Kp ω).map cpl = Kp ω} ≠ 0 := fun z => by
    rw [bal,measureReal_def,z] at h; simp at h
  obtain ⟨ω,a,g⟩ := ((frequently_ae_mem_iff.2 n).and_eventually kp_good).exists
  refine ⟨Kp ω,g,a,?_⟩
  have := mb_symm g.1 a
  unfold mb at this; linarith

/-- **Theorem 8.1(c).** -/
theorem theorem_81c {ε : ℝ} (he : 0 < ε)
    (h : nu {x | ∃ᶠ n : ℕ in atTop, (n:ℝ)^(1+ε) < tn n x} ≠ 0) :
    1+ε ≤ chip ∧ ε*gam/Real.log 2 ≤ bal ∧ ∃ η, Gd η ∧ η.map cpl = η ∧ freq η = 1/2 := by
  have g0 := gam_pos
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨x,a,p⟩ := ((frequently_ae_mem_iff.2 h).and_eventually theorem_81.1).exists
  have c : 1+ε ≤ chip := p.2.2.1.ge_of fun e e0 => by
    refine ((show ∃ᶠ n : ℕ in atTop, (n:ℝ)^(1+ε) < tn n x from a).and_eventually
      (tendsto_logn'.eventually_gt_atTop 0)).mono fun n q => ?_
    have n0 : (0:ℝ) < n := by
      by_contra! t
      have : (n:ℝ) = 0 := le_antisymm t (Nat.cast_nonneg _)
      have q2 := q.2
      rw [this,Real.log_zero] at q2; exact lt_irrefl _ q2
    have := (Real.log_lt_log (by positivity) q.1).le
    rw [Real.log_rpow n0] at this
    rw [lt_div_iff₀ q.2]
    nlinarith [q.2]
  have b := theorem_81.2.2.2
  have d : ε ≤ bal*Real.log 2/gam := by linarith
  rw [le_div_iff₀ g0] at d
  have f : ε*gam/Real.log 2 ≤ bal := by rwa [div_le_iff₀ l2]
  exact ⟨c,f,balanced_exists (lt_of_lt_of_le (by positivity) f)⟩

/-- **Theorem 8.1(d).** -/
theorem theorem_81d (h : 27/67*Real.log 2/gam < chip-1) : Ergodic (zsh 1) nu := by
  by_contra n
  have b := theorem_81.2.2.2
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (kap_le n).1 l2.le) gam_pos.le
  linarith
theorem theorem_81d_number (h : 1.6890 ≤ chip) : Ergodic (zsh 1) nu := by
  by_contra n
  have b := theorem_81.2.2.2
  have k := kap_le n
  rw [kap_eq] at k
  linarith [k.2.1,k.2.2]

end Kol.Dk
#print axioms Kol.Dk.lemma_82b
#print axioms Kol.Dk.theorem_81
#print axioms Kol.Dk.theorem_81c
#print axioms Kol.Dk.theorem_81d_number
