import HdConv
import SrCorR
import CpOne

/-!
# measures/history-density, Theorem 4 (a)

* `freq_eq`: at the row Δ^n x the density d_n is the frequency f_n of the type of the n-cell of site 0 among the
  n-cells of the row (in the ergodic component of x).
* `four_a_law`: so d_n under Q has the law of this frequency under ν.
* `theorem_four_a`: if d > 0 almost surely, then 𝔟 = 0.
* `theorem_four_a_growth`: if d > 0 almost surely, then (log M_h)/h → γ, that is, h_* = γ.
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open FL (Kp bal kp_good)
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal

variable {x y : ℤ → Bool}

/-- The number of j < M with S^j x ∈ E. -/
noncomputable def vis (E : Set (ℤ → Bool)) (M : ℕ) (x : ℤ → Bool) : ℝ :=
  ∑ j ∈ Finset.range M, E.indicator (fun _ => (1:ℝ)) (zsh j x)

lemma measurable_vis {E : Set (ℤ → Bool)} (hE : MeasurableSet E) (M : ℕ) : Measurable (vis E M) := by
  unfold vis
  exact Finset.measurable_fun_sum _ fun j _ => (measurable_const.indicator hE).comp (measurable_zsh _)

lemma iter_zsh (j : ℕ) (x : ℤ → Bool) : (zsh 1)^[j] x = zsh j x := by
  induction j with
  | zero => funext z; simp [zsh]
  | succ j ih => rw [Function.iterate_succ_apply',ih,zsh_zsh,add_comm]; push_cast; rfl

/-- The share of the visits, from every site of the row. -/
theorem visits {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    ∀ᵐ x ∂nu, ∀ z : ℤ, Tendsto (fun M : ℕ => vis E M (zsh z x)/M) atTop (𝓝 ((Kp x).real E)) := by
  refine ae_all_iff.2 fun z => ae_comp (measurableSet_tendsto_fun
    (fun M => ((measurable_vis hE M).comp (measurable_zsh z)).div_const _) (meas_kp E hE)) ?_
  filter_upwards [kp_good,kp_self] with ω g s
  have : IsProbabilityMeasure (Kp ω) := g.1.1
  have b := g.2.ae_tendsto_birkhoffAverage (g := E.indicator fun _ => (1:ℝ))
    ((integrable_const _).indicator hE)
  have c := (mp_zsh g.1 z).quasiMeasurePreserving.ae b
  filter_upwards [c,s] with x c s
  rw [s]
  have i : ∫ y, E.indicator (fun _ => (1:ℝ)) y ∂Kp ω = (Kp ω).real E := integral_indicator_one hE
  rw [i] at c
  refine c.congr fun M => ?_
  rw [Dk.birk_eq,vis]
  simp only [iter_zsh]

open Classical in
/-- Copies among the first cells. -/
lemma card_cells {p S : ℕ → Prop} {e : ℕ → ℕ} (m : StrictMono e) (h : ∀ j, p j ↔ ∃ k, j = e k ∧ S k) (N : ℕ) :
    ((Finset.range (e N)).filter p).card = ((Finset.range N).filter S).card := by
  rw [← Finset.card_image_of_injective ((Finset.range N).filter S) m.injective]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image,h]
  constructor
  · rintro ⟨a,k,rfl,b⟩; exact ⟨k,⟨m.lt_iff_lt.1 a,b⟩,rfl⟩
  · rintro ⟨k,⟨a,b⟩,rfl⟩; exact ⟨m a,k,rfl,b⟩

/-- The cells of a row that begins with a cell. -/
lemma start_iff (n : ℕ) (hx : x ∈ Xs) (h0 : tl n x = 0) (j : ℕ) :
    tl n (zsh j x) = 0 ↔ ∃ k, j = ds n x k ∧ True := by
  have c (k : ℕ) : (ds n x k:ℤ) = Dk.En n x k := by rw [ds_cast n hx,Dk.En_zero,h0,sub_zero]
  constructor
  · intro e
    obtain ⟨i,hi⟩ := Dk.exists_tile n hx (j:ℤ)
    have a := (Dk.tile_start n hx hi).1
    rw [e] at a
    have i0 : 0 ≤ i := by
      by_contra q
      have := (Dk.En_mono n hx).monotone (show i+1 ≤ 0 by omega)
      rw [Dk.En_zero,h0] at this
      omega
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le i0
    exact ⟨k,by have := c k; omega,trivial⟩
  · rintro ⟨k,rfl,_⟩
    have m := Dk.En_mono n hx (show (k:ℤ) < k+1 by omega)
    have := (Dk.tile_start n hx (i := k) (z := Dk.En n x k) ⟨le_rfl,m⟩).1
    rw [c,this,sub_self]

lemma vis_card (E : Set (ℤ → Bool)) (M : ℕ) (x : ℤ → Bool) [DecidablePred fun j : ℕ => zsh j x ∈ E] :
    vis E M x = ((Finset.range M).filter fun j : ℕ => zsh j x ∈ E).card := by
  rw [vis,Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases c : zsh j x ∈ E
  · rw [indicator_of_mem c,ite_eq_left c]
  · rw [indicator_of_notMem c,ite_eq_right c]

/-- The n-types among the cells of a row that begins with a cell. -/
lemma freq_start (n : ℕ) {z : Z} (hx : z.1 ∈ Xs) (h0 : tl n z.1 = 0) {a b : ℝ} (b0 : 0 < b)
    (A : Tendsto (fun M : ℕ => vis (Of n (kz n z.1) 0) M z.1/M) atTop (𝓝 a))
    (B : Tendsto (fun M : ℕ => vis {x | tl n x = 0} M z.1/M) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ => (cn 1 (Sm n (Uq.up^[n] z)) N:ℝ)/N) atTop (𝓝 (a/b)) := by
  classical
  have m := ds_mono n hx
  have t := m.tendsto_atTop
  have A := A.comp t
  have B := B.comp t
  refine (A.div B b0.ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have e0 : 0 < ds n z.1 N := (Nat.zero_le _).trans_lt (m hN)
  have b1 : vis {x | tl n x = 0} (ds n z.1 N) z.1 = N := by
    rw [vis_card]
    have := card_cells m (start_iff n hx h0) N
    rw [Finset.filter_true,Finset.card_range] at this
    exact_mod_cast this
  have a1 : vis (Of n (kz n z.1) 0) (ds n z.1 N) z.1 = cn 1 (Sm n (Uq.up^[n] z)) N := by
    rw [vis_card]
    refine congrArg Nat.cast (card_cells m (fun j => ?_) N)
    have q : zsh j z.1 ∈ Of n (kz n z.1) 0 ↔ ad n (zsh j z.1) = ad n z.1 := by
      rw [ad_eq n hx (zsh_mem_Xs hx _),h0]
      constructor
      · rintro ⟨p,q⟩; exact ⟨p,by simpa using q⟩
      · rintro ⟨p,q⟩; exact ⟨p,by simpa using q⟩
    rw [q,ad_iff n hx]
    exact exists_congr fun k => and_congr Iff.rfl (by rw [one_mul]; exact kz_Sm n hx k)
  show vis _ _ _/_/(vis _ _ _/_) = _
  have e0' : (ds n z.1 N:ℝ) ≠ 0 := by exact_mod_cast e0.ne'
  rw [a1,b1,div_div_div_cancel_right₀ e0']

/-- **The density d_n of the row Δ^n x is the frequency of the type of the n-cell of site 0.** -/
theorem freq_eq (n : ℕ) : ∀ᵐ z ∂(nu.prod fm),
    (D 1 (n+1:ℕ) (Uq.up^[n+1] z)).toReal = Sr.fq (Kp z.1) (n+1) (kz (n+1) z.1) := by
  have V : ∀ᵐ x ∂nu, ∀ v ∈ KS (n+1), ∀ z : ℤ,
      Tendsto (fun M : ℕ => vis (Of (n+1) v 0) M (zsh z x)/M) atTop (𝓝 ((Kp x).real (Of (n+1) v 0))) :=
    (Finset.eventually_all _).2 fun v _ => visits (measurableSet_Of _ _ _)
  filter_upwards [below_ae n (N := n+1) (by omega),
    Measure.quasiMeasurePreserving_fst.ae (ae_Xs nu_mem),
    Measure.quasiMeasurePreserving_fst.ae V,
    Measure.quasiMeasurePreserving_fst.ae (visits (Sr.meas_tl (n+1))),
    Measure.quasiMeasurePreserving_fst.ae kp_good] with z a hx v s g
  have a1 := rt_real (D_ne _ _ _) a.1
  rw [Sw_nat] at a1
  set t := tl (n+1) z.1
  have hz : tl (n+1) z.1 ≤ t ∧ t < th (n+1) z.1 := by
    have := tl_nonpos_th_pos (n+1) hx; exact ⟨le_rfl,by omega⟩
  have e : Uq.up^[n+1] (mv t z) = Uq.up^[n+1] z := by
    have := up_En (n+1) z hx 0
    rwa [Dk.En_zero,mv_zero] at this
  have k : kz (n+1) (mv t z).1 = kz (n+1) z.1 := kz_zsh (n+1) hx hz
  have h0 : tl (n+1) (mv t z).1 = 0 := by
    have := (tile_zsh (n+1) hx hz).1
    rw [sub_self] at this; exact this
  have b := freq_start (n+1) (z := mv t z) (zsh_mem_Xs hx _) h0 (Sr.aa_pos (n+1) g.1)
    (by rw [k]; exact v _ (mem_KS.2 (len_kz _ _)) t) (s t)
  rw [e] at b
  exact tendsto_nhds_unique a1 b

/-- **Theorem 4 (a), first step**: d_n under Q has the law of the frequency of the type of the n-cell under ν. -/
theorem four_a_law (n : ℕ) : Q.map (fun w => (D 1 (n+1:ℕ) (pt w)).toReal) =
    nu.map fun x => Sr.fq (Kp x) (n+1) (kz (n+1) x) := by
  have mD : Measurable fun z => (D 1 (n+1:ℕ) z).toReal := (measurable_D 1 _).ennreal_toReal
  have mf : Measurable fun x => Sr.fq (Kp x) (n+1) (kz (n+1) x) :=
    Sr.meas_key (n+1) fun v => (Sr.meas_fq (n+1) v).comp FL.measurable_Kp
  rw [lemma_one mD (n := n) (fun x s t g => by rw [D_low n (by omega) x s t g]),Measure.map_congr (freq_eq n)]
  have : (nu.prod fm).map Prod.fst = nu := by rw [Measure.map_fst_prod,measure_univ,one_smul]
  conv_rhs => rw [← this]
  exact (Measure.map_map mf measurable_fst).symm

/-- **Theorem 4 (a)**: positive densities leave no room for balanced components. -/
theorem theorem_four_a (hd : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) : bal = 0 := by
  by_contra ne
  have b0 : 0 < bal := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
  set c := bal*Real.log 2
  have c0 : 0 < c := mul_pos b0 (Real.log_pos (by norm_num))
  have mD (n : ℕ) : Measurable fun w => (D 1 (n+1:ℕ) (pt w)).toReal :=
    (measurable_D 1 _).ennreal_toReal.comp Uq.measurable_pt
  have mf (n : ℕ) : Measurable fun x => Sr.fq (Kp x) (n+1) (kz (n+1) x) :=
    Sr.meas_key (n+1) fun v => (Sr.meas_fq (n+1) v).comp FL.measurable_Kp
  let F : ℕ → ℝ → ℝ := fun n t => -Real.log t/((n+1:ℕ):ℝ)
  have mF (n : ℕ) : Measurable (F n) := Real.measurable_log.neg.div_const _
  have same (n : ℕ) : Q {w | F n (D 1 (n+1:ℕ) (pt w)).toReal < c/2} =
      nu {x | F n (Sr.fq (Kp x) (n+1) (kz (n+1) x)) < c/2} := by
    have m : MeasurableSet {t | F n t < c/2} := measurableSet_lt (mF n) measurable_const
    have := congrArg (fun μ : Measure ℝ => μ {t | F n t < c/2}) (four_a_law n)
    rwa [Measure.map_apply (mD n) m,Measure.map_apply (mf n) m] at this
  have A : Tendsto (fun n => nu {x | F n (Sr.fq (Kp x) (n+1) (kz (n+1) x)) < c/2}) atTop (𝓝 (nu ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      (fun n => measurableSet_lt ((mF n).comp (mf n)) measurable_const) ?_
    filter_upwards [Sr.corollary_R_a] with x hx
    filter_upwards [((tendsto_add_atTop_iff_nat 1).2 hx).eventually_const_lt (show c/2 < c by linarith)] with n hn
    exact iff_of_false (not_lt.2 hn.le) id
  have B : Tendsto (fun n => Q {w | F n (D 1 (n+1:ℕ) (pt w)).toReal < c/2}) atTop (𝓝 (Q univ)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
      (fun n => measurableSet_lt ((mF n).comp (mD n)) measurable_const) ?_
    filter_upwards [hd] with w hw
    have ne : d 1 (pt w) ≠ ⊤ := ((d_one 1 _).trans_lt ENNReal.one_lt_top).ne
    have p := ENNReal.toReal_pos hw.ne' ne
    have t : Tendsto (fun n : ℕ => -Real.log (d 1 (pt w)).toReal/((n+1:ℕ):ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [t.eventually_lt_const (show 0 < c/2 by linarith)] with n hn
    refine iff_of_true (lt_of_le_of_lt ?_ hn) trivial
    have l := Real.log_le_log p (ENNReal.toReal_mono (D_ne _ _ _) (iInf_le (fun n : ℕ => D 1 n (pt w)) (n+1)))
    show -Real.log _/_ ≤ _
    gcongr
  simp only [same] at B
  have := tendsto_nhds_unique A B
  rw [measure_empty,measure_univ] at this
  exact zero_ne_one this

/-- If 𝔟 > 0, then d = 0 almost surely. -/
theorem zero_of_bal (h : 0 < bal) : ∀ᵐ w ∂Q, d 1 (pt w) = 0 :=
  theorem_one_b.resolve_left fun c => h.ne' (theorem_four_a c)

/-- If ν is ergodic, then d = 0 almost surely. -/
theorem zero_of_ergodic (h : Ergodic (zsh 1) nu) : ∀ᵐ w ∂Q, d 1 (pt w) = 0 :=
  zero_of_bal (by rw [FL.bal_one h]; exact one_pos)

/-- **Theorem 4 (a), h_* = γ**: the number M_h of the copies of the h-history of site 0 in its h-cell grows
like the length of the cell. -/
theorem theorem_four_a_growth (hd : ∀ᵐ w ∂Q, 0 < d 1 (pt w)) :
    ∀ᵐ w ∂Q, Tendsto (fun h : ℕ => Real.log (Mc h (pt w))/h) atTop (𝓝 gam) := by
  filter_upwards [hd,theorem_one_c,ok_ae,ae_row growth] with w p c o g
  have p := ENNReal.toReal_pos p.ne' ((d_one 1 (pt w)).trans_lt ENNReal.one_lt_top).ne
  have l := (Real.continuousAt_log p.ne').tendsto.comp c
  have l := l.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have := l.add g
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [c.eventually_const_lt p] with h hh
  have a : 0 < ln h w.1 := ln_pos h o.1
  have b : (Mc h (pt w):ℝ) ≠ 0 := fun q => by rw [q,zero_div] at hh; exact lt_irrefl _ hh
  show Real.log (_/_)/_+_ = _
  rw [Real.log_div b a.ne']; ring

end Kol.Hd
