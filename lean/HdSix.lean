import HdFour
import EsBridge

/-!
# measures/history-density, Theorem 6 (a): fair columns

The row has the law ν and the column of site 0 is fair and independent of the row. F(n,h) of even-stretches
(`Kol.Es.FF`) is the mean of the share of the sites of the h-cell of site 0 with its n-type (`mean_Sh`).

* `theorem_six_a`: E[d] = inf F(n,h).
* `theorem_six_a_iff`: d = 0 almost surely if and only if F(n,h) takes arbitrarily small values.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Asymptotics Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal Kol.Ca

variable {x y : ℤ → Bool}

/-! ### Densities in cells -/

open Classical in
/-- The number of the sites of S in the h-cell of site 0. -/
noncomputable def nb (S : Set ℤ) (h : ℕ) (x : ℤ → Bool) : ℕ := ((Finset.Ico (tl h x) (th h x)).filter (· ∈ S)).card

lemma set_count {S : Set ℤ} (z0 : 0 ∈ S) {h a b : ℕ} (ha : th h x = a) (hb : tl h x = -b) :
    nb S h x+1 = cn 1 (S) a+cn (-1) (S) (b+1) ∨ a = 0 := by
  classical
  unfold nb
  by_cases a0 : a = 0
  · exact .inr a0
  left
  set A := ((Finset.range a).filter fun k : ℕ => 1*(k:ℤ) ∈ S).image fun k : ℕ => (k:ℤ)
  set B := ((Finset.range (b+1)).filter fun k : ℕ => -1*(k:ℤ) ∈ S).image fun k : ℕ => -(k:ℤ)
  have U : (Finset.Ico (tl h x) (th h x)).filter (· ∈ S) = A ∪ B := by
    ext j
    rw [Finset.mem_filter,Finset.mem_Ico,ha,hb,Finset.mem_union,Finset.mem_image,Finset.mem_image]
    simp only [Finset.mem_filter,Finset.mem_range,one_mul,neg_one_mul]
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      rcases le_total 0 j with s | s
      · lift j to ℕ using s
        exact .inl ⟨j,⟨by omega,r⟩,rfl⟩
      · obtain ⟨k,rfl⟩ := Int.exists_eq_neg_ofNat s
        exact .inr ⟨k,⟨by omega,r⟩,rfl⟩
    · rintro (⟨k,⟨p,q⟩,rfl⟩ | ⟨k,⟨p,q⟩,rfl⟩)
      · exact ⟨⟨by omega,by omega⟩,q⟩
      · exact ⟨⟨by omega,by omega⟩,q⟩
  have I : A ∩ B = {0} := by
    ext j
    simp only [A,B,Finset.mem_inter,Finset.mem_image,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k,-,p⟩,⟨l,-,q⟩⟩; omega
    · rintro rfl
      exact ⟨⟨0,⟨by omega,by simpa using z0⟩,by simp⟩,⟨0,⟨by omega,by simpa using z0⟩,by simp⟩⟩
  have cA : A.card = cn 1 (S) a := Finset.card_image_of_injective _ Nat.cast_injective
  have cB : B.card = cn (-1) (S) (b+1) :=
    Finset.card_image_of_injective _ (neg_injective.comp Nat.cast_injective)
  have := Finset.card_union_add_card_inter A B
  rw [← U,I,Finset.card_singleton,cA,cB] at this
  exact this

theorem set_lim {S : Set ℤ} (z0 : 0 ∈ S) {e : ℝ≥0∞} (ne : e ≠ ⊤) (hz : x ∈ Xs)
    (ex : ∀ R : ℕ, ∃ m, tl m x ≤ -(R:ℤ) ∧ (R:ℤ) ≤ th m x)
    (hr : Tendsto (rt 1 S) atTop (𝓝 e)) (hl : Tendsto (rt (-1) S) atTop (𝓝 e)) :
    Tendsto (fun h : ℕ => (nb S h x : ℝ)/ln h x) atTop (𝓝 e.toReal) := by
  have p (m : ℕ) := tl_nonpos_th_pos m hz
  let a : ℕ → ℕ := fun m => (th m x).toNat
  let b : ℕ → ℕ := fun m => (-tl m x).toNat
  have ea (m : ℕ) : th m x = a m := (Int.toNat_of_nonneg (p m).2.le).symm
  have eb (m : ℕ) : tl m x = -b m := by
    have : ((b m : ℕ):ℤ) = -tl m x := Int.toNat_of_nonneg (by have := (p m).1; omega)
    omega
  have ma : Monotone a := monotone_nat_of_le_succ fun m => by
    have := (tile_mono m hz).2; rw [ea,ea] at this; exact_mod_cast this
  have mb : Monotone b := monotone_nat_of_le_succ fun m => by
    have := (tile_mono m hz).1; rw [eb,eb] at this; omega
  have Ta : Tendsto a atTop atTop := tendsto_atTop_atTop_of_monotone ma fun R => by
    obtain ⟨m,hm⟩ := ex R; have := hm.2; rw [ea] at this; exact ⟨m,by exact_mod_cast this⟩
  have Tb : Tendsto b atTop atTop := tendsto_atTop_atTop_of_monotone mb fun R => by
    obtain ⟨m,hm⟩ := ex R; have := hm.1; rw [eb] at this; exact ⟨m,by omega⟩
  have L (m : ℕ) : ln m x = (a m : ℝ)+b m := by
    unfold ln; rw [ea,eb]; push_cast; ring
  have Lp (m : ℕ) : (1:ℝ) ≤ a m := by
    have := (p m).2; rw [ea] at this; exact_mod_cast this
  have oa := (count_o ne hr).comp_tendsto Ta
  have ob := (count_o ne hl).comp_tendsto ((tendsto_add_atTop_nat 1).comp Tb)
  have oc : (fun _ : ℕ => e.toReal-1) =o[atTop] fun m : ℕ => ln m x := by
    refine isLittleO_const_left.2 (.inr ?_)
    refine tendsto_abs_atTop_atTop.comp (tendsto_atTop_mono (fun m => ?_) (tendsto_natCast_atTop_atTop.comp Ta))
    rw [L]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have oa' := oa.trans_isBigO (k := fun m : ℕ => ln m x) (IsBigO.of_bound 1 (.of_forall fun m => by
    show ‖((a m : ℕ):ℝ)‖ ≤ 1*‖ln m x‖
    rw [L,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have ob' := ob.trans_isBigO (k := fun m : ℕ => ln m x) (IsBigO.of_bound 1 (.of_forall fun m => by
    show ‖((b m+1 : ℕ):ℝ)‖ ≤ 1*‖ln m x‖
    rw [L,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul]
    push_cast; have := Lp m; linarith))
  have s := ((oa'.add ob').add oc).tendsto_div_nhds_zero.add_const e.toReal
  rw [zero_add] at s
  refine s.congr fun m => ?_
  have c := (set_count z0 (ea m) (eb m)).resolve_right fun q => by
    have := Lp m; rw [q] at this; norm_num at this
  have c' : (nb S m x : ℝ)+1 = cn 1 (S) (a m)+cn (-1) (S) (b m+1) := by exact_mod_cast c
  have l0 : (a m : ℝ)+b m ≠ 0 := by have := Lp m; positivity
  rw [L]
  show (((cn 1 (S) (a m) : ℝ)-e.toReal*(a m : ℕ))+((cn (-1) (S) (b m+1) : ℝ)-e.toReal*((b m+1 : ℕ):ℝ))+
    (e.toReal-1))/((a m : ℝ)+b m)+e.toReal = _
  rw [div_add' _ _ _ l0]
  congr 1
  push_cast
  linarith

/-! ### Means over fair columns -/

lemma pre_onto (v : List Bool) : ∃ s : R, ρ v.length s = v := by
  induction v with
  | nil => exact ⟨fun _ => true,rfl⟩
  | cons a v ih => obtain ⟨s,hs⟩ := ih; exact ⟨DZ.Ray.cons a s,by rw [List.length_cons,Fx.pre_cons',hs]⟩

lemma pre_set {n : ℕ} {v : List Bool} (hv : v ∈ Es.LS n) :
    MeasurableSet {s : R | ρ n s = v} ∧ fm.real {s : R | ρ n s = v} = (1/2)^n := by
  obtain ⟨t,ht⟩ := pre_onto v
  rw [Es.mem_LS.1 hv] at ht
  have e : {s : R | ρ n s = v} = Cy n t := by
    ext s
    show ρ n s = v ↔ Agr n s t
    rw [← ht,Ca.pre_agr]
  rw [e]
  exact ⟨DZ.Ray.measurableSet_Cy n t,by
    rw [measureReal_def,DZ.Ray.fm_Cy,ENNReal.toReal_ofReal (by positivity)]⟩

lemma pre_form (n : ℕ) (G : List Bool → ℝ) (s : R) :
    G (ρ n s) = ∑ v ∈ Es.LS n, {s : R | ρ n s = v}.indicator (fun _ => G v) s := by
  rw [Finset.sum_eq_single_of_mem (ρ n s) (Es.mem_LS.2 (DZ.Ray.length_pre _ _))]
  · rw [indicator_of_mem]; rfl
  · intro v _ h; rw [indicator_of_notMem]; exact fun q => h q.symm

lemma measurable_pre (n : ℕ) (G : List Bool → ℝ) : Measurable fun s : R => G (ρ n s) := by
  rw [funext (pre_form n G)]
  exact Finset.measurable_fun_sum _ fun v hv => measurable_const.indicator (pre_set hv).1

/-- The mean of a function of n fair letters. -/
lemma fair_mean (n : ℕ) (G : List Bool → ℝ) : ∫ s, G (ρ n s) ∂fm = Es.av n G := by
  rw [integral_congr_ae (.of_forall (pre_form n G)),
    integral_finsetSum _ fun v hv => (integrable_const _).indicator (pre_set hv).1,Es.av,Finset.sum_div]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [integral_indicator_const _ (pre_set hv).1,(pre_set hv).2,smul_eq_mul,one_div,inv_pow]
  ring

/-! ### The share of the n-type of site 0 in its h-cell -/

/-- The share of the sites of the h-cell of site 0 with the n-type of site 0. -/
noncomputable def Sh (n h : ℕ) (z : Z) : ℝ := nb (Sw n z) h z.1/ln h z.1

lemma nb_sum (S : Set ℤ) (h : ℕ) (x : ℤ → Bool) :
    (nb S h x:ℝ) = ∑ j ∈ Finset.Ico (tl h x) (th h x), S.indicator (fun _ => (1:ℝ)) j := by
  classical
  rw [nb,Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases c : j ∈ S
  · rw [indicator_of_mem c,ite_eq_left c]
  · rw [indicator_of_notMem c,ite_eq_right c]

lemma measurable_Sh (n h : ℕ) : Measurable (Sh n h) := by
  suffices q : Measurable fun z : Z => (nb (Sw n z) h z.1:ℝ) from q.div ((measurable_ln h).comp measurable_fst)
  rw [show (fun z : Z => (nb (Sw n z) h z.1:ℝ)) = _ from funext fun z => nb_sum (Sw n z) h z.1]
  have : Measurable fun q : Z × (ℤ × ℤ) => ∑ j ∈ Finset.Ico q.2.1 q.2.2, (Sw n q.1).indicator (fun _ => (1:ℝ)) j :=
    measurable_from_prod_countable_left fun p => by
      have (j : ℤ) : Measurable fun z : Z => (Sw n z).indicator (fun _ => (1:ℝ)) j :=
        (measurable_const (a := (1:ℝ))).indicator (s := {z : Z | j ∈ Sw n z}) (meas_Sw n j)
      exact Finset.measurable_fun_sum (Finset.Ico p.1 p.2) fun j _ => this j
  exact this.comp (measurable_id.prodMk
    (((measurable_tl h).comp measurable_fst).prodMk ((measurable_th h).comp measurable_fst)))

lemma Sh_nonneg (n h : ℕ) (z : Z) (hz : z.1 ∈ Xs) : 0 ≤ Sh n h z := div_nonneg (Nat.cast_nonneg _) (ln_pos h hz).le

lemma Sh_le (n h : ℕ) (z : Z) (hz : z.1 ∈ Xs) : Sh n h z ≤ 1 := by
  classical
  refine div_le_one_of_le₀ ?_ (ln_pos h hz).le
  have a : nb (Sw n z) h z.1 ≤ (Finset.Ico (tl h z.1) (th h z.1)).card := Finset.card_filter_le _ _
  rw [← card_tile h hz]
  exact_mod_cast a

lemma g_Bf (w s : List Bool) : Od.g val w s = Bf w s := by
  induction s generalizing w with
  | nil => rfl
  | cons c s ih => rw [Od.g,ih,Od.X_E]; rfl

/-- The n-types in a cell, read from its first site. -/
lemma cell_type {n h : ℕ} (hx : x ∈ Xs) (s : R) {j : ℕ} (hj : j < Lty (kz h x)) :
    Es.ty val (Wty (kz h x)) (ρ n (cr x (tl h x) s)) j = x (tl h x+j) :: ρ n (cr x (tl h x+j) s) := by
  have w := wd_tile h hx
  have L := congrArg List.length w
  rw [length_wd] at L
  set t := tl h x
  have w' : Wty (kz h x) = wd (zsh t x) 0 (th h x-t).toNat := by rw [← w,wd_zsh,zero_add]
  have hj' : j < (th h x-t).toNat := by rw [L]; exact hj
  rw [Es.ty,w',Es.wd_get _ hj',Es.wd_take _ hj'.le,g_Bf,← Fx.pre_gw,zsh_apply,add_comm (j:ℤ) t,cr_add,cr_nat]
  rfl

/-- The mean over the fair column, for a place i of the cell. -/
noncomputable def plc (n : ℕ) (T : List Bool) (i : ℕ) : ℝ :=
  Es.av n fun y => (Es.ct val (Wty T) y (Es.ty val (Wty T) y i):ℝ)/Lty T

lemma Sh_col (n h : ℕ) (hx : x ∈ Xs) (s : R) : Sh n h (x,s) =
    (fun y => (Es.ct val (Wty (kz h x)) y (Es.ty val (Wty (kz h x)) y (-tl h x).toNat):ℝ)/Lty (kz h x))
      (ρ n (cr x (tl h x) s)) := by
  classical
  have p := tl_nonpos_th_pos h hx
  have L : (th h x-tl h x).toNat = Lty (kz h x) := by
    have := congrArg List.length (wd_tile h hx); rwa [length_wd] at this
  have i0 : (-tl h x).toNat < Lty (kz h x) := by omega
  have i1 : tl h x+((-tl h x).toNat:ℕ) = 0 := by omega
  have c0 := cell_type (n := n) (h := h) hx s i0
  rw [i1,cr_zero] at c0
  show (nb _ _ _:ℝ)/_ = _
  rw [ln_eq h hx]
  beta_reduce
  congr 2
  rw [c0,nb,Es.ct]
  show ((Finset.Ico (tl h x) (th h x)).filter (· ∈ Sw n (x,s))).card = _
  symm
  refine Finset.card_bij (fun j _ => tl h x+(j:ℤ)) ?_ (fun a _ b _ q => by simpa using q) ?_
  · intro j hj
    have a := Finset.mem_filter.1 hj
    have b : j < Lty (kz h x) := Finset.mem_range.1 a.1
    refine Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega,by omega⟩,?_⟩
    have c := a.2
    rw [cell_type hx s b,List.cons.injEq,Ca.pre_agr] at c
    rw [Sw_nat]; exact c
  · intro j hj
    have a := Finset.mem_filter.1 hj
    have b := Finset.mem_Ico.1 a.1
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j = tl h x+k := ⟨(j-tl h x).toNat,by omega⟩
    have k1 : k < Lty (kz h x) := by omega
    refine ⟨k,Finset.mem_filter.2 ⟨Finset.mem_range.2 k1,?_⟩,rfl⟩
    rw [cell_type hx s k1,List.cons.injEq,Ca.pre_agr]
    have c := a.2
    rw [Sw_nat] at c; exact c

lemma col_mean (n h : ℕ) (hx : x ∈ Xs) : ∫ s, Sh n h (x,s) ∂fm = plc n (kz h x) (-tl h x).toNat := by
  rw [integral_congr_ae (.of_forall (Sh_col n h hx)),plc]
  set G : List Bool → ℝ := fun y => (Es.ct val (Wty (kz h x)) y (Es.ty val (Wty (kz h x)) y (-tl h x).toNat):ℝ)/Lty (kz h x)
  rw [← fair_mean]
  have m := Fx.Au_mp (cr_Au x (tl h x))
  conv_rhs => rw [← m.map_eq]
  exact (integral_map m.measurable.aemeasurable (measurable_pre n G).aestronglyMeasurable).symm

lemma plc_bd (n : ℕ) (T : List Bool) (i : ℕ) : |plc n T i| ≤ 1 := by
  have c : Es.av n (fun _ => 1) = 1 := by
    rw [Es.av,Finset.sum_const,Es.card_LS,nsmul_eq_mul,mul_one]; push_cast; exact div_self (by positivity)
  rw [abs_le]
  constructor
  · refine (by norm_num : (-1:ℝ) ≤ 0).trans ?_
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  · refine (Es.av_mono fun y _ => ?_).trans_eq c
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    have : Es.ct val (Wty T) y (Es.ty val (Wty T) y i) ≤ (Wty T).length :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact_mod_cast this

lemma plc_sum (n : ℕ) (T : List Bool) : (∑ i ∈ Finset.range (Lty T), plc n T i)/Lty T =
    Es.av n fun y => ∑ u ∈ KS n, ((Es.ct val (Wty T) y u:ℝ)/Lty T)^2 := by
  unfold plc Es.av
  rw [← Finset.sum_div,Finset.sum_comm,div_right_comm,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (t := KS n) (g := fun i => Es.ty val (Wty T) y i)
    fun i _ => Es.ty_mem (Es.mem_LS.1 hy) _ i,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_congr rfl fun i hi => show _ = (Es.ct val (Wty T) y u:ℝ)/Lty T by
    rw [(Finset.mem_filter.1 hi).2],Finset.sum_const,nsmul_eq_mul]
  show (Es.ct val (Wty T) y u:ℝ)*_/_ = _
  ring

/-- **F(n,h) is the mean of the share of the sites of the h-cell with the n-type of site 0.** -/
theorem mean_Sh (n h : ℕ) : ∫ z, Sh n h z ∂(nu.prod fm) = Es.FF n h := by
  have i : Integrable (Sh n h) (nu.prod fm) := by
    refine Integrable.of_bound (measurable_Sh n h).aestronglyMeasurable 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem)] with z hz
    rw [Real.norm_of_nonneg (Sh_nonneg n h z hz)]; exact Sh_le n h z hz
  have mφ : Measurable fun x => plc n (kz h x) (-tl h x).toNat :=
    Sr.meas_key h fun T => (measurable_from_top (f := fun t : ℤ => plc n T (-t).toNat)).comp (measurable_tl h)
  have t := integral_tileAvg_mul nu_mem h mφ (g := fun _ => 1) measurable_const (fun x => plc_bd n _ _) (N := 1)
    (fun _ => by norm_num) fun _ _ _ _ _ => rfl
  simp only [mul_one] at t
  rw [integral_prod _ i,integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => col_mean n h hx),← t]
  have e : ∀ᵐ x ∂nu, tileAvg h (fun x => plc n (kz h x) (-tl h x).toNat) x =
      (fun T => (∑ i ∈ Finset.range (Lty T), plc n T i)/Lty T) (kz h x) := by
    filter_upwards [ae_Xs nu_mem] with x hx
    have p := tl_nonpos_th_pos h hx
    have L : (th h x-tl h x).toNat = Lty (kz h x) := by
      have := congrArg List.length (wd_tile h hx); rwa [length_wd] at this
    unfold tileAvg
    rw [ln_eq h hx]
    beta_reduce
    congr 1
    symm
    refine Finset.sum_bij (fun j _ => tl h x+(j:ℤ)) (fun j hj => ?_) (fun a _ b _ q => by simpa using q) (fun j hj => ?_)
      fun j hj => ?_
    · have := Finset.mem_range.1 hj
      exact Finset.mem_Ico.2 ⟨by omega,by omega⟩
    · have := Finset.mem_Ico.1 hj
      exact ⟨(j-tl h x).toNat,Finset.mem_range.2 (by omega),by omega⟩
    · have := Finset.mem_range.1 hj
      have q : tl h x ≤ tl h x+(j:ℤ) ∧ tl h x+(j:ℤ) < th h x := ⟨by omega,by omega⟩
      rw [kz_zsh h hx q,(tile_zsh h hx q).1]
      congr 1; omega
  rw [integral_congr_ae e,integral_kz h fun T => (∑ i ∈ Finset.range (Lty T), plc n T i)/Lty T,Es.two_one_F]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [nu_kz hT,HH]
  rw [plc_sum]

/-! ### Theorem 6 (a) -/

lemma dns_fair : ∀ᵐ z ∂(nu.prod fm), Dns z := lw_Pr.dns

lemma Sh_lim (n : ℕ) : ∀ᵐ z ∂(nu.prod fm), Tendsto (fun h => Sh n h z) atTop (𝓝 (D 1 n z).toReal) := by
  filter_upwards [dns_fair,Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem),
    Measure.quasiMeasurePreserving_fst.ae (ae_exhaust nu_mem)] with z a b c
  have z0 : (0:ℤ) ∈ Sw n z := ⟨rfl,fun _ _ => rfl⟩
  exact set_lim (x := z.1) z0 (D_ne _ _ _) b c (a.tright n) (a.tleft n)

/-- The mean of d_n is the limit of F(n,h). -/
lemma F_lim (n : ℕ) : Tendsto (Es.FF n) atTop (𝓝 (∫ z, (D 1 n z).toReal ∂(nu.prod fm))) := by
  have := tendsto_integral_of_dominated_convergence (μ := nu.prod fm) (F := fun h => Sh n h) (fun _ => (1:ℝ))
    (fun h => (measurable_Sh n h).aestronglyMeasurable) (integrable_const _) (fun h => by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem)] with z hz
      rw [Real.norm_of_nonneg (Sh_nonneg n h z hz)]; exact Sh_le n h z hz) (Sh_lim n)
  exact this.congr fun h => mean_Sh n h

lemma D_real_le (N : ℕ∞) (z : Z) : ‖(D 1 N z).toReal‖ ≤ 1 := by
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (D_le 1 N z)

lemma d_real_int : Integrable (fun z => (d 1 z).toReal) (nu.prod fm) :=
  Integrable.of_bound (measurable_d 1).ennreal_toReal.aestronglyMeasurable 1 (.of_forall fun z => by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (d_one 1 z))

lemma D_lim : Tendsto (fun n : ℕ => ∫ z, (D 1 n z).toReal ∂(nu.prod fm)) atTop
    (𝓝 (∫ z, (d 1 z).toReal ∂(nu.prod fm))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (measurable_D 1 n).ennreal_toReal.aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun z => D_real_le n z) ?_
  filter_upwards [dns_fair] with z h
  exact (ENNReal.tendsto_toReal ((d_one 1 z).trans_lt ENNReal.one_lt_top).ne).comp h.lim

lemma d_le_F (n h : ℕ) : ∫ z, (d 1 z).toReal ∂(nu.prod fm) ≤ Es.FF n h := by
  refine le_trans ?_ ((Es.prop_four_F n).le_of_tendsto (F_lim n) h)
  exact integral_mono d_real_int (Integrable.of_bound (measurable_D 1 n).ennreal_toReal.aestronglyMeasurable 1
    (.of_forall fun z => D_real_le n z)) fun z => ENNReal.toReal_mono (D_ne _ _ _) (iInf_le _ n)

/-- E[d] is approached by F(n,h). -/
lemma F_near {e : ℝ} (he : ∫ z, (d 1 z).toReal ∂(nu.prod fm) < e) : ∃ n h, Es.FF n h < e := by
  obtain ⟨n,hn⟩ := (D_lim.eventually_lt_const he).exists
  obtain ⟨h,hh⟩ := ((F_lim n).eventually_lt_const hn).exists
  exact ⟨n,h,hh⟩

/-- **Theorem 6 (a)**: for fair columns, E[d] = inf F(n,h). -/
theorem theorem_six_a : ∫ z, (d 1 z).toReal ∂(nu.prod fm) = ⨅ p : ℕ × ℕ, Es.FF p.1 p.2 := by
  refine le_antisymm (le_ciInf fun p => d_le_F _ _) (le_of_forall_gt fun e he => ?_)
  obtain ⟨n,h,q⟩ := F_near he
  exact (ciInf_le ⟨_,by rintro _ ⟨p,rfl⟩; exact d_le_F p.1 p.2⟩ (n,h)).trans_lt q

/-- **Theorem 6 (a)**, second sentence. -/
theorem theorem_six_a_iff : (∀ᵐ z ∂(nu.prod fm), d 1 z = 0) ↔ ∀ e > 0, ∃ n h, Es.FF n h < e := by
  have z : ∫ z, (d 1 z).toReal ∂(nu.prod fm) = 0 ↔ ∀ᵐ z ∂(nu.prod fm), d 1 z = 0 := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ => ENNReal.toReal_nonneg) d_real_int]
    refine eventually_congr (.of_forall fun z => ?_)
    show (d 1 z).toReal = 0 ↔ _
    rw [ENNReal.toReal_eq_zero_iff]
    exact or_iff_left ((d_one 1 z).trans_lt ENNReal.one_lt_top).ne
  rw [← z]
  constructor
  · intro h e he
    exact F_near (h.trans_lt he)
  · intro h
    refine le_antisymm (le_of_forall_gt fun e he => ?_) (integral_nonneg fun _ => ENNReal.toReal_nonneg)
    obtain ⟨n,k,q⟩ := h e he
    exact (d_le_F n k).trans_lt q

end Kol.Hd
