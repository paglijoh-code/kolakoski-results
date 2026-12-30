import HdLab

/-!
# measures/history-density, Appendix D, Lemma 2

* `Dh h z` = D_h = 1 − d_{h+1}/d_h; `Oh h x` = O_h, the share of the odd distances among the later sites with the
  h-address of site 0.
* `D_pos`: the density of the n-type is positive, almost surely.
* `lemma_two_a`: E_Q D_h = E_ν O_h for h ≥ 1.
* `lemma_two_b`: E_ν[O_h; L_h ≥ 2m] ≤ 2·o(m).
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal

variable {x y : ℤ → Bool}

/-! ### Positive densities -/

lemma Kz_pos (σ : ℤ) {A : Set Z} (hA : MeasurableSet A) : ∀ᵐ z ∂Pr, z ∈ A → 0 < Kz (mv σ) Pr z A := by
  have m : Measurable fun z => Kz (mv σ) Pr z A := Kernel.measurable_coe _ hA
  set J : Set Z := {z | Kz (mv σ) Pr z A = 0}
  have mJ : MeasurableSet J := m (measurableSet_singleton 0)
  have z0 : Pr (A ∩ J) = 0 := by
    rw [split_set (f := mv σ) (hA.inter mJ),lintegral_eq_zero_iff (Kernel.measurable_coe _ (hA.inter mJ))]
    filter_upwards [Kz_eq (mv_mp σ)] with w k
    show Kz (mv σ) Pr w (A ∩ J) = 0
    by_cases c : Kz (mv σ) Pr w A = 0
    · exact measure_mono_null inter_subset_left c
    · refine measure_mono_null inter_subset_right (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [k] with u e q
      exact c (by rw [← e]; exact q)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 z0] with z h hz
  exact bot_lt_iff_ne_bot.2 fun c => h ⟨hz,c⟩

theorem D_pos {μ : Measure Z} (h : Lw μ) (σ : ℤ) (n : ℕ) : ∀ᵐ z ∂μ, 0 < D σ n z := by
  refine h.null (n := n) (measurableSet_lt measurable_const (measurable_D σ n)) (fun x s t g => by
    rw [D_lev σ n x s t g]) (all_Ty (n := n) (p := fun _ _ z => 0 < D σ n z) fun a v => ?_)
  filter_upwards [Kz_pos σ (meas_Ty n a v),D_Kz σ n a v] with z p q hz
  rw [q hz]; exact p hz

/-! ### Lemma 2 (a) -/

/-- D_h = 1 − d_{h+1}/d_h. -/
noncomputable def Dh (h : ℕ) (z : Z) : ℝ := 1-(D 1 (h+1:ℕ) z).toReal/(D 1 h z).toReal
/-- O_h. -/
noncomputable def Oh (h : ℕ) (x : ℤ → Bool) : ℝ := Cp.ra (ad h) x/2

lemma measurable_Dh (h : ℕ) : Measurable (Dh h) :=
  ((measurable_D 1 _).ennreal_toReal.div (measurable_D 1 _).ennreal_toReal).const_sub 1
lemma cl_ad (h : ℕ) : Cp.Cl (ad h) := fun w => by
  have e : {x : ℤ → Bool | ad h x = w} = {x | kz h x = w.take (h+1)} ∩
      {x | List.replicate (-tl h x).toNat true = w.drop (h+1)} := by
    ext x
    have l := len_kz h x
    constructor
    · rintro rfl
      exact ⟨by rw [ad,List.take_left' l]; rfl,by rw [ad,List.drop_left' l]; rfl⟩
    · rintro ⟨a,b⟩
      show _++_ = _
      rw [show kz h x = _ from a,show List.replicate _ _ = _ from b,List.take_append_drop]
  rw [e]
  exact (measurableSet_kz h {w.take (h+1)}).inter ((measurable_tl h) (MeasurableSet.of_discrete (s := {t : ℤ |
    List.replicate (-t).toNat true = w.drop (h+1)})))
lemma measurable_Oh (h : ℕ) : Measurable (Oh h) := (Cp.measurable_ra (cl_ad h)).div_const _
lemma Oh_nonneg (h : ℕ) (x : ℤ → Bool) : 0 ≤ Oh h x := by have := Cp.ra_nonneg (ad h) x; unfold Oh; linarith
lemma Oh_le (h : ℕ) (x : ℤ → Bool) : Oh h x ≤ 1 := by have := Cp.ra_le (ad h) x; unfold Oh; linarith

lemma D_low (n : ℕ) {N : ℕ} (hN : N ≤ n+2) : Low n (D 1 N) := fun x s t g => by
  unfold D; rw [Sw_nat,Sw_nat,Sm_low x hN g]
lemma Dh_low (n : ℕ) : Low n (Dh (n+1)) := fun x s t g => by
  unfold Dh; rw [D_low n (by omega) x s t g,D_low n (by omega) x s t g]

lemma D_ne (σ : ℤ) (N : ℕ∞) (z : Z) : D σ N z ≠ ⊤ := ((D_le σ N z).trans_lt ENNReal.one_lt_top).ne

lemma rt_real {S : Set ℤ} {e : ℝ≥0∞} (he : e ≠ ⊤) (h : Tendsto (rt 1 S) atTop (𝓝 e)) :
    Tendsto (fun N : ℕ => (cn 1 S N:ℝ)/N) atTop (𝓝 e.toReal) := by
  refine ((ENNReal.tendsto_toReal he).comp h).congr fun N => ?_
  exact ENNReal.toReal_ofReal (by positivity)

/-- What is known of the densities at the row Δ^h x. -/
lemma below_ae (n : ℕ) {N : ℕ} (hN : N ≤ n+2) : ∀ᵐ z ∂(nu.prod fm),
    Tendsto (rt 1 (Sw N (Uq.up^[n+1] z))) atTop (𝓝 (D 1 N (Uq.up^[n+1] z))) ∧ 0 < D 1 N (Uq.up^[n+1] z) := by
  refine lemma_one_ae (n := n) (p := fun y => Tendsto (rt 1 (Sw N y)) atTop (𝓝 (D 1 N y)) ∧ 0 < D 1 N y)
    ((measurableSet_tendsto_fun (measurable_rt 1 N) (measurable_D 1 N)).inter
      (measurableSet_lt measurable_const (measurable_D 1 N))) (fun x s t g => ?_) ?_
  · have a : Sw N (x,s) = Sw N (x,t) := by rw [Sw_nat,Sw_nat,Sm_low x hN g]
    show (Tendsto (rt 1 (Sw N (x,s))) atTop (𝓝 (D 1 N (x,s))) ∧ 0 < D 1 N (x,s)) = _
    rw [a,D_low n hN x s t g]
  · have := (lim_D lw_Q 1 N).and (D_pos lw_Q 1 N)
    exact ae_of_ae_map Uq.measurable_pt.aemeasurable this

/-- **D_h for the row Δ^h x is O_h.** -/
theorem Dh_up (n : ℕ) : ∀ᵐ z ∂(nu.prod fm), Dh (n+1) (Uq.up^[n+1] z) = Oh (n+1) z.1 := by
  filter_upwards [below_ae n (N := n+1) (by omega),below_ae n (N := n+2) le_rfl,
    Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem),
    Measure.quasiMeasurePreserving_fst.ae (Cp.dl_ae (cl_ad (n+1)))] with z a b hx l
  have a1 := rt_real (D_ne _ _ _) a.1
  have b1 := rt_real (D_ne _ _ _) b.1
  rw [Sw_nat] at a1 b1
  exact share (n+1) hx a1 b1 (ENNReal.toReal_pos a.2.ne' (D_ne _ _ _)) l.2

/-- The law of D_h under Q is the law of O_h under ν. -/
theorem lemma_two_law (n : ℕ) : Q.map (fun w => Dh (n+1) (pt w)) = nu.map (Oh (n+1)) := by
  rw [lemma_one (measurable_Dh _) (Dh_low n),Measure.map_congr (Dh_up n)]
  have : (nu.prod fm).map Prod.fst = nu := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  conv_rhs => rw [← this]
  exact (Measure.map_map (measurable_Oh _) measurable_fst).symm

/-- **Lemma 2 (a).** -/
theorem lemma_two_a {h : ℕ} (hh : 1 ≤ h) : ∫ w, Dh h (pt w) ∂Q = ∫ x, Oh h x ∂nu := by
  obtain ⟨n,rfl⟩ : ∃ n, h = n+1 := ⟨h-1,by omega⟩
  have a : ∫ w, Dh (n+1) (pt w) ∂Q = ∫ t, t ∂Q.map (fun w => Dh (n+1) (pt w)) :=
    (integral_map ((measurable_Dh _).comp Uq.measurable_pt).aemeasurable measurable_id.aestronglyMeasurable).symm
  have b : ∫ x, Oh (n+1) x ∂nu = ∫ t, t ∂nu.map (Oh (n+1)) :=
    (integral_map (measurable_Oh _).aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [a,b,lemma_two_law]

/-! ### Lemma 2 (b) -/

/-- The share depends only on the set of the later copies. -/
lemma dl_congr {c c' : (ℤ → Bool) → List Bool} (e : ∀ j : ℕ, c (zsh j x) = c x ↔ c' (zsh j y) = c' y) :
    Cp.dl c x = Cp.dl c' y := by
  have p : (fun j : ℕ => c (zsh j x) = c x) = fun j : ℕ => c' (zsh j y) = c' y := funext fun j => propext (e j)
  have t (k : ℕ) : Cp.tm c k x = Cp.tm c' k y := by unfold Cp.tm; rw [p]
  have m : (fun K => Cp.ms Cp.pI c K x) = fun K => Cp.ms Cp.pI c' K y := by
    funext K; unfold Cp.ms; simp only [Cp.lb_index,t]
  have r : Cp.Rc c x ↔ Cp.Rc c' y := by
    unfold Cp.Rc; rw [show {j : ℕ | c (zsh j x) = c x} = {j : ℕ | c' (zsh j y) = c' y} from Set.ext e]
  have g : x ∈ Cp.Gs c ↔ y ∈ Cp.Gs c' := by
    show (_ ∧ ∃ L, Tendsto (fun K => Cp.ms Cp.pI c K x) atTop (𝓝 L)) ↔ _
    rw [m,r]; rfl
  by_cases q : x ∈ Cp.Gs c
  · rw [Cp.dl,Cp.dl,indicator_of_mem q,indicator_of_mem (g.1 q),m]
  · rw [Cp.dl_out q,Cp.dl_out fun c => q (g.2 c)]

/-- O_h is the same at all sites of a cell. -/
theorem Oh_cell (h : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl h x ≤ z ∧ z < th h x) : Oh h (zsh z x) = Oh h x := by
  unfold Oh Cp.ra
  rw [dl_congr (x := zsh z x) (y := x) (c := ad h) (c' := ad h) fun j => ?_]
  have hy := zsh_mem_Xs hx z
  have b : Dk.En h x 0 ≤ z ∧ z < Dk.En h x (0+1) := by rw [zero_add,Dk.En_zero,Dk.En_one]; exact hz
  have s := Dk.En_zsh h hx b
  rw [ad_iff h hy,ad_iff h hx]
  refine exists_congr fun k => ?_
  rw [kz_zsh h hx hz,s,zero_add,zsh_zsh,sub_add_cancel]
  refine and_congr ?_ Iff.rfl
  rw [ds,ds,s,s,zero_add,zero_add,sub_sub_sub_cancel_right]

/-- L_h ≥ 2m, and at least m sites of the cell are not to the left of site 0. -/
def Hm (m h : ℕ) (x : ℤ → Bool) : Prop := 2*(m:ℤ) ≤ th h x-tl h x ∧ (m:ℤ) ≤ th h x
lemma meas_Hm (m h : ℕ) : MeasurableSet {x | Hm m h x} :=
  (measurableSet_le measurable_const ((measurable_th h).sub (measurable_tl h))).inter
    (measurableSet_le measurable_const (measurable_th h))

open Classical in
/-- The word of m letters, on the event with the h-address. -/
noncomputable def cc (m h : ℕ) (x : ℤ → Bool) : List Bool := Cp.pw m x++(if Hm m h x then true :: ad h x else [])

lemma cl_cc (m h : ℕ) : Cp.Cl (cc m h) := fun w => by
  classical
  have e : {x : ℤ → Bool | cc m h x = w} = {x | Cp.pw m x = w.take m} ∩
      (({x | Hm m h x} ∩ {x | w.drop m = true :: (w.drop m).tail ∧ ad h x = (w.drop m).tail}) ∪
        ({x | Hm m h x}ᶜ ∩ {_x | w.drop m = []})) := by
    ext x
    have l : (Cp.pw m x).length = m := length_wd _ _ _
    have s : cc m h x = w ↔ Cp.pw m x = w.take m ∧ (if Hm m h x then true :: ad h x else []) = w.drop m := by
      constructor
      · rintro rfl
        exact ⟨by rw [cc,List.take_left' l],by rw [cc,List.drop_left' l]⟩
      · rintro ⟨a,b⟩; rw [cc,a,b,List.take_append_drop]
    refine s.trans (and_congr Iff.rfl ?_)
    by_cases c : Hm m h x
    · rw [ite_eq_left c]
      constructor
      · intro e; exact .inl ⟨c,by rw [← e]; exact ⟨rfl,rfl⟩⟩
      · rintro (⟨_,a,b⟩ | ⟨a,_⟩)
        · rw [a,b]
        · exact absurd c a
    · rw [ite_eq_right c]
      constructor
      · intro e; exact .inr ⟨c,e.symm⟩
      · rintro (⟨a,_⟩ | ⟨_,b⟩)
        · exact absurd a c
        · exact b.symm
  rw [e]
  exact (Cp.cl_pw m _).inter (((meas_Hm m h).inter ((MeasurableSet.const _).inter (cl_ad h _))).union
    ((meas_Hm m h).compl.inter (MeasurableSet.const _)))

lemma cc_pw (m h : ℕ) (x y : ℤ → Bool) (e : cc m h x = cc m h y) : Cp.pw m x = Cp.pw m y :=
  List.append_inj_left e (by rw [Cp.pw,Cp.pw,length_wd,length_wd])

/-- On the event the address determines the word. -/
lemma cc_ad {m h : ℕ} (hx : x ∈ Xs) (hm : Hm m h x) (hy : y ∈ Xs) : ad h y = ad h x ↔ cc m h y = cc m h x := by
  classical
  constructor
  · intro e
    have k := (ad_eq h hx hy).1 e
    have l := len_cell h hx hy k.1
    have a := (addr_iff_key h hy hx).2 k
    have s := addr_eq h hy hx a.2
    have hm' : Hm m h y := by unfold Hm at *; omega
    have w : Cp.pw m y = Cp.pw m x := by
      have p := tl_nonpos_th_pos h hy
      refine congrArg List.ofFn (funext fun i => ?_)
      have := s.2.2 (0+(i:ℕ)) (by omega) (by have := hm'.2; have := i.2; omega)
      rw [a.1] at this
      exact Bool.xor_left_inj.1 this
    rw [cc,cc,ite_eq_left hm,ite_eq_left hm',e,w]
  · intro e
    have w := List.append_inj_right e (by rw [Cp.pw,Cp.pw,length_wd,length_wd])
    rw [ite_eq_left hm] at w
    split_ifs at w with c
    exact List.tail_eq_of_cons_eq w

lemma Oh_cc {m h : ℕ} (hx : x ∈ Xs) (hm : Hm m h x) : Cp.ra (ad h) x = Cp.ra (cc m h) x := by
  rw [Cp.ra,Cp.ra,dl_congr fun j => cc_ad hx hm (zsh_mem_Xs hx j)]

lemma on_Hm (m h : ℕ) : ∫ x, {x | Hm m h x}.indicator (fun _ => (1:ℝ)) x*Oh h x ∂nu ≤ Cp.om m := by
  have a := Cp.oo_anti (Cp.cl_pw m) (cl_cc m h) (cc_pw m h)
  have b := Cp.int_ra (cl_cc m h)
  have c : ∫ x, {x | Hm m h x}.indicator (fun _ => (1:ℝ)) x*Oh h x ∂nu ≤ ∫ x, Cp.ra (cc m h) x/2 ∂nu := by
    refine integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (Oh_nonneg h x)) ?_ ?_
    · exact (Integrable.of_bound (Cp.measurable_ra (cl_cc m h)).aestronglyMeasurable 2 (.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Cp.ra_nonneg _ _)]; exact Cp.ra_le _ _)).div_const _
    · filter_upwards [ae_Xs nu_mem] with x hx
      by_cases q : Hm m h x
      · rw [indicator_of_mem (show x ∈ {x | Hm m h x} from q),one_mul,Oh,Oh_cc hx q]
      · rw [indicator_of_notMem (show x ∉ {x | Hm m h x} from q),zero_mul]
        have := Cp.ra_nonneg (cc m h) x; positivity
  rw [integral_div,b] at c
  unfold Cp.om; linarith

/-- At least half of the places of a long cell belong to the event. -/
lemma half_cell {m h : ℕ} (hx : x ∈ Xs) (hm : 2*(m:ℤ) ≤ th h x-tl h x) :
    1/2 ≤ tileAvg h ({x | Hm m h x}.indicator fun _ => (1:ℝ)) x := by
  classical
  rw [tileAvg,le_div_iff₀ (ln_pos h hx)]
  have p := tl_nonpos_th_pos h hx
  have s : Finset.Ico (tl h x) (th h x-m+1) ∩ Finset.Ico (tl h x) (th h x) ⊆ Finset.Ico (tl h x) (th h x) :=
    Finset.inter_subset_right
  have e : ∀ z ∈ Finset.Ico (tl h x) (th h x-m+1) ∩ Finset.Ico (tl h x) (th h x),
      {x | Hm m h x}.indicator (fun _ => (1:ℝ)) (zsh z x) = 1 := fun z hz => by
    rw [Finset.mem_inter,Finset.mem_Ico,Finset.mem_Ico] at hz
    refine indicator_of_mem (show Hm m h (zsh z x) from ?_) _
    have := tile_zsh h hx hz.2
    unfold Hm; omega
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg s fun z _ _ => indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [Finset.sum_congr rfl e,Finset.sum_const,nsmul_eq_mul,mul_one]
  have c : th h x-tl h x ≤ 2*((Finset.Ico (tl h x) (th h x-m+1) ∩ Finset.Ico (tl h x) (th h x)).card:ℤ) := by
    rw [Finset.Ico_inter_Ico,max_self,Int.card_Ico]
    rcases le_total (th h x-m+1) (th h x) with g | g
    · rw [min_eq_left g]; omega
    · rw [min_eq_right g]; omega
  have c' : ((th h x-tl h x:ℤ):ℝ) ≤ 2*((Finset.Ico (tl h x) (th h x-m+1) ∩ Finset.Ico (tl h x) (th h x)).card:ℝ) := by
    exact_mod_cast c
  unfold ln; linarith

/-- **Lemma 2 (b).** -/
theorem lemma_two_b (h m : ℕ) : ∫ x in {x | 2*(m:ℝ) ≤ ln h x}, Oh h x ∂nu ≤ 2*Cp.om m := by
  set L : Set (ℤ → Bool) := {x | 2*(m:ℝ) ≤ ln h x}
  have mL : MeasurableSet L := measurableSet_le measurable_const (measurable_ln h)
  have iL (x) : x ∈ L ↔ 2*(m:ℤ) ≤ th h x-tl h x := by
    show 2*(m:ℝ) ≤ ((_:ℤ):ℝ) ↔ _
    exact_mod_cast Iff.rfl
  set φ : (ℤ → Bool) → ℝ := {x | Hm m h x}.indicator fun _ => 1
  set g : (ℤ → Bool) → ℝ := L.indicator (Oh h)
  have mφ : Measurable φ := measurable_const.indicator (meas_Hm m h)
  have mg : Measurable g := (measurable_Oh h).indicator mL
  have g0 (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => Oh_nonneg h _) x
  have g1 (x) : g x ≤ 1 := indicator_le_self' (fun _ _ => Oh_nonneg h _) x |>.trans (Oh_le h x)
  have φ1 (x) : |φ x| ≤ 1 := by
    by_cases q : x ∈ {x | Hm m h x}
    · simp only [φ,indicator_of_mem q]; norm_num
    · simp only [φ,indicator_of_notMem q]; norm_num
  have t := integral_tileAvg_mul nu_mem h mφ mg φ1 (N := 1) (fun x => by rw [abs_of_nonneg (g0 x)]; exact g1 x)
    fun x hx z a b => by
      have l := ln_zsh h hx ⟨a,b⟩
      by_cases q : x ∈ L
      · have q' : zsh z x ∈ L := by show 2*(m:ℝ) ≤ ln h (zsh z x); rw [l]; exact q
        simp only [g,indicator_of_mem q,indicator_of_mem q']; exact Oh_cell h hx ⟨a,b⟩
      · have q' : zsh z x ∉ L := fun c => q (by have c : 2*(m:ℝ) ≤ ln h (zsh z x) := c; rwa [l] at c)
        simp only [g,indicator_of_notMem q,indicator_of_notMem q']
  have s : ∫ x, φ x*g x ∂nu = ∫ x, φ x*Oh h x ∂nu := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    show φ x*g x = φ x*Oh h x
    by_cases q : x ∈ {x | Hm m h x}
    · simp only [g,indicator_of_mem ((iL x).2 q.1)]
    · simp only [φ,indicator_of_notMem q,zero_mul]
  have ma : AEStronglyMeasurable (fun x => tileAvg h φ x*g x) nu := by
    have : Measurable (tileAvg h φ) := measurable_tileAvg h mφ
    exact (this.mul mg).aestronglyMeasurable
  have i : Integrable (fun x => tileAvg h φ x*g x) nu := .of_bound ma 1 (by
    filter_upwards [ae_Xs nu_mem] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (g0 x)]
    exact (mul_le_mul (tileAvg_abs_le h φ1 hx) (g1 x) (g0 x) zero_le_one).trans_eq (one_mul 1))
  have u : ∫ x, g x/2 ∂nu ≤ ∫ x, tileAvg h φ x*g x ∂nu := by
    refine integral_mono_of_nonneg (.of_forall fun x => by have := g0 x; positivity) i ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    by_cases q : x ∈ L
    · have := half_cell hx ((iL x).1 q)
      have := mul_le_mul_of_nonneg_right this (g0 x)
      linarith
    · have : g x = 0 := indicator_of_notMem q _
      rw [this]; simp
  rw [integral_div,t,s] at u
  have v := on_Hm m h
  rw [← integral_indicator mL]
  change ∫ x, g x ∂nu ≤ _
  linarith

end Kol.Hd
