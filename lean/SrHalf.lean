import SrEnt

/-! short-returns, Proposition D, (5.6): the two halves of a cell. The h-cell of site 0 consists of
one (h−1)-cell, or of two, its halves; J_h tells in which of them site 0 lies. Here h = m+1. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- J_{m+1}: site 0 lies in the second m-cell of its (m+1)-cell. -/
def JJ (m : ℕ) (x : ℤ → Bool) : Bool := decide (dig (DD^[m] x) = 2)

lemma it_zsh (m : ℕ) (hx : x ∈ Xs) {z : ℤ} (hz : tl m x ≤ z ∧ z < th m x) :
    DD^[m] (zsh z x) = DD^[m] x := by
  induction m generalizing x z with
  | zero =>
    have : z = 0 := by simp only [tl,th] at hz; omega
    rw [this,zsh_zero]
  | succ m ih =>
    have hN := noTri_of_mem_Xs hx
    obtain ⟨k,hk⟩ := exists_inRun hN z
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hk.DD_eq hN]
    exact ih (DD_mem_Xs hx) (idx_mem hx hk hz)

lemma JJ_const (m : ℕ) : ∀ x ∈ Xs, ∀ z, tl m x ≤ z → z < th m x → JJ m (zsh z x) = JJ m x :=
  fun _ hx _ a b => by rw [JJ,it_zsh m hx ⟨a,b⟩]; rfl

lemma kz_up (m : ℕ) : ∀ x ∈ Xs, ∀ z, tl m x ≤ z → z < th m x → kz (m+1) (zsh z x) = kz (m+1) x :=
  fun _ hx _ a b => by
    have := tile_mono m hx
    exact kz_zsh (m+1) hx ⟨by omega,by omega⟩

lemma fm_JJ (m : ℕ) : Fm (JJ m) := ⟨Set.toFinite _,fun b => by
  have : Measurable (JJ m) := (measurable_of_countable (fun d : Fin 3 => decide (d = 2))).comp
    (measurable_dig.comp (measurable_DD.iterate m))
  exact this (measurableSet_singleton b)⟩

/-- The left end of the (m+1)-cell among the ends of the m-cells. -/
lemma tl_succ (m : ℕ) (x : ℤ → Bool) : tl (m+1) x = Dk.En m x (st (DD^[m] x)) := by
  induction m generalizing x with
  | zero => simp [tl,Dk.En,rs_zero]
  | succ m ih => rw [tl,ih (DD x),Dk.En,Function.iterate_succ_apply]

/-- The type of a cell and the number of the half determine the half and its place. -/
lemma half_det (m : ℕ) (hx : x ∈ Xs) (hy : y ∈ Xs) (k : kz (m+1) x = kz (m+1) y)
    (j : JJ m x = JJ m y) : tl m x-tl (m+1) x = tl m y-tl (m+1) y ∧ kz m x = kz m y := by
  have p : tl m x-tl (m+1) x = tl m y-tl (m+1) y := by
    have s (x : ℤ → Bool) : JJ m x = true ↔ st (DD^[m] x) = -1 := by
      rw [JJ,decide_eq_true_iff,dig_eq_two_iff]
    rcases st_cases (DD^[m] x) with a | a <;> rcases st_cases (DD^[m] y) with b | b
    · -- the start of the big cell
      have key : ∀ {x : ℤ → Bool}, x ∈ Xs → st (DD^[m] x) = -1 →
          zsh (tl (m+1) x) x ∈ Xs ∧ kz (m+1) (zsh (tl (m+1) x) x) = kz (m+1) x ∧
          tl (m+1) (zsh (tl (m+1) x) x) = 0 ∧ th m (zsh (tl (m+1) x) x) = tl m x-tl (m+1) x := by
        intro x hx a
        have t := tl_nonpos_th_pos (m+1) hx
        have e := tl_succ m x
        rw [a] at e
        have i := En_mono m hx (show (-1:ℤ) < 0 by omega)
        refine ⟨zsh_mem_Xs hx _,kz_zsh _ hx ⟨le_rfl,by omega⟩,?_,?_⟩
        · rw [(tile_zsh _ hx ⟨le_rfl,by omega⟩).1,sub_self]
        · rw [← En_one,En_zsh m hx (i := -1) ⟨e.ge,by rw [e]; exact i⟩]
          norm_num [En_zero]
      obtain ⟨x1,x2,x3,x4⟩ := key hx a.1
      obtain ⟨y1,y2,y3,y4⟩ := key hy b.1
      obtain ⟨u,v⟩ := key_down (Nat.le_succ m) x1 y1 (by rw [x2,y2,k]) (by rw [x3,y3])
      have lx := ln_int m x1
      have ly := ln_int m y1
      rw [u] at lx
      rw [← x4,← y4]; omega
    · have := (s y).1 (j.symm.trans ((s x).2 a.1)); omega
    · have := (s x).1 (j.trans ((s y).2 b.1)); omega
    · rw [tl_succ,tl_succ,a.1,b.1,En_zero,En_zero]; omega
  refine ⟨p,?_⟩
  have tx := tl_nonpos_th_pos m hx
  have ty := tl_nonpos_th_pos m hy
  have mx := tile_mono m hx
  have my := tile_mono m hy
  have h := (key_down (Nat.le_succ m) (zsh_mem_Xs hx (tl m x)) (zsh_mem_Xs hy (tl m y))
    (by rw [kz_zsh _ hx ⟨mx.1,by omega⟩,kz_zsh _ hy ⟨my.1,by omega⟩,k])
    (by rw [(tile_zsh _ hx ⟨mx.1,by omega⟩).1,(tile_zsh _ hy ⟨my.1,by omega⟩).1]; omega)).1
  rwa [kz_zsh _ hx ⟨le_rfl,by omega⟩,kz_zsh _ hy ⟨le_rfl,by omega⟩] at h

/-- I(J_h ; T_n | T_h) for h = m+1 under a law, in nats. -/
noncomputable def Inf (η : Law) (n m : ℕ) : ℝ :=
  Hc η (JJ m) (kz (m+1))-Hc η (JJ m) (fun x => (kz n x,kz (m+1) x))

/-- H(T_n | T_h, J_h) = H(T_n | T_{h−1}). -/
lemma Hc_half (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) :
    Hc η (kz n) (fun x => (JJ m x,kz (m+1) x)) = Hc η (kz n) (kz m) := by
  rw [Hc_cell hη h (fm_kz m) (kz_const m) fun _ _ _ _ k => k]
  refine Hc_cell hη h ((fm_JJ m).pair (fm_kz (m+1)))
    (fun x hx z a b => by rw [JJ_const m x hx z a b,kz_up m x hx z a b]) fun x hx y hy k => ?_
  obtain ⟨a,b⟩ := Prod.mk_inj.1 k
  exact (half_det m hy hx b a).2

/-- The mutual information is symmetric: it is the growth of the conditional entropy of T_n. -/
theorem Inf_eq (hη : η ∈ MX) {n m : ℕ} (h : n ≤ m) :
    Inf η n m = Hc η (kz n) (kz (m+1))-Hc η (kz n) (kz m) := by
  have := MX.prob hη
  have a := Hc_chain (μ := η) (fm_JJ m) (fm_kz n) (fm_kz (m+1))
  have b := Hc_chain (μ := η) (fm_kz n) (fm_JJ m) (fm_kz (m+1))
  have c : Hc η (fun x => (JJ m x,kz n x)) (kz (m+1)) = Hc η (fun x => (kz n x,JJ m x)) (kz (m+1)) :=
    Hc_congr (X := univ) (.of_forall fun _ => mem_univ _)
      (fun x _ y _ => by simp only [Prod.mk_inj]; tauto) fun _ _ _ _ => Iff.rfl
  rw [Hc_half hη h] at b
  rw [Inf]; linarith

lemma Hc_self (n : ℕ) [IsFiniteMeasure η] : Hc η (kz n) (kz n) = 0 := by
  have : ∀ᵐ x ∂η, -Real.log (ms η (fun y => (kz n y,kz n y)) x/ms η (kz n) x) = 0 := by
    filter_upwards [ms_pos (μ := η) (fm_kz n)] with x p
    have : ms η (fun y => (kz n y,kz n y)) x = ms η (kz n) x := by
      unfold ms; congr 1; ext y; exact Prod.mk_inj.trans (and_self_iff)
    rw [this,div_self p.ne',Real.log_one,neg_zero]
  rw [Hc,integral_congr_ae this,integral_zero]

/-- **Proposition D, (5.6)**: the entropy inside a tile is the sum over the levels h = m+1 of the
information that the n-type gives about the half. -/
theorem five_six {n H : ℕ} (h : n ≤ H) : ENT n H = ∑ m ∈ Finset.Ico n H, Inf nu n m := by
  have e (m : ℕ) (k : n ≤ m) : ENT n m = Hc nu (kz n) (kz m) := Ent_eq nu_mem k
  rw [Finset.sum_congr rfl fun m hm => Inf_eq nu_mem (Finset.mem_Ico.1 hm).1,
    Finset.sum_Ico_sub (fun m => Hc nu (kz n) (kz m)) h,Hc_self,sub_zero,e H h]

/-- The part of the (m+1)-cell taken by the m-cell of site 0 is the conditional probability of J. -/
lemma half_share (hη : η ∈ MX) (m : ℕ) : ∀ᵐ x ∂η,
    ms η (fun y => (JJ m y,kz (m+1) y)) x/ms η (kz (m+1)) x = ln m x/ln (m+1) x := by
  have := MX.prob hη
  filter_upwards [ae_Xs hη,ms_pos (μ := η) (fm_kz (m+1))] with x hx p
  have o (n : ℕ) (hx : x ∈ Xs) : ms η (kz n) x = Lty (kz n x)*W0 η n (kz n x) := by
    have := mass_key hη inv_Xs n (kz n x)
    rwa [Xs_inter hη,Xs_inter hη] at this
  -- the sites of the half, by their offsets
  let a := (tl m x-tl (m+1) x).toNat
  have tx := tl_nonpos_th_pos m hx
  have mx := tile_mono m hx
  have l1 := ln_int m hx
  have l2 := ln_int (m+1) hx
  have s : ms η (fun y => (JJ m y,kz (m+1) y)) x =
      ∑ i ∈ Finset.range (Lty (kz m x)), η.real (Of (m+1) (kz (m+1) x) (a+i)) := by
    rw [← measureReal_biUnion_finset]
    · refine measureReal_congr ?_
      filter_upwards [ae_Xs hη] with y hy
      change (JJ m y,kz (m+1) y) = (JJ m x,kz (m+1) x) ↔ y ∈ ⋃ i ∈ _, _
      simp only [Prod.mk_inj,Set.mem_iUnion,Finset.mem_range,exists_prop,Of,Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      have ty := tl_nonpos_th_pos m hy
      have my := tile_mono m hy
      constructor
      · rintro ⟨j,k⟩
        obtain ⟨u,v⟩ := half_det m hy hx k j
        have l3 := ln_int m hy
        rw [v] at l3
        exact ⟨(-tl m y).toNat,by omega,k,by omega⟩
      · rintro ⟨i,hi,k,t⟩
        -- the site y is a site of a copy of the cell of x
        let z : ℤ := tl m x+i
        have hz : tl m x ≤ z ∧ z < th m x := by omega
        have hz' : tl (m+1) x ≤ z ∧ z < th (m+1) x := by omega
        have e := (addr_iff_key (m+1) hy (zsh_mem_Xs hx z)).2
          ⟨by rw [kz_zsh _ hx hz',k],by rw [(tile_zsh _ hx hz').1,t]; omega⟩
        have d : JJ m y = JJ m (zsh z x) := by
          have := congrFun e.2 (Fin.last m)
          change dig (DD^[m] y) = dig (DD^[m] (zsh z x)) at this
          rw [JJ,this]; rfl
        exact ⟨d.trans (JJ_const m x hx z hz.1 hz.2),k⟩
    · intro i _ j _ ij
      refine Set.disjoint_left.2 fun y hi hj => ij ?_
      have := hi.2.symm.trans hj.2
      omega
    · exact fun i _ => measurableSet_Of _ _ _
  have u : ∀ i ∈ Finset.range (Lty (kz m x)), η.real (Of (m+1) (kz (m+1) x) (a+i)) =
      W0 η (m+1) (kz (m+1) x) := fun i hi => by
    have := offset_uniform hη inv_Xs (m+1) (y := kz (m+1) x) (j := a+i)
      (by rw [Finset.mem_range] at hi; omega)
    rwa [Xs_inter hη,Xs_inter hη] at this
  rw [o (m+1) hx] at p
  have w := pos_of_mul_pos_right p (Nat.cast_nonneg _)
  rw [s,Finset.sum_congr rfl u,Finset.sum_const,Finset.card_range,nsmul_eq_mul,o (m+1) hx,ln_eq m hx,
    ln_eq (m+1) hx,mul_div_mul_right _ _ w.ne']

lemma log_ln_int (m : ℕ) (hη : η ∈ MX) : Integrable (fun x => Real.log (ln m x)) η := by
  have := MX.prob hη
  refine ((fm_kz m).integrable fun t => Real.log (Lty t)).congr ?_
  filter_upwards [ae_Xs hη] with x hx; rw [ln_eq m hx]

/-- H(J_h | T_h) = 𝔼 log L_h − 𝔼 log L_{h−1}. -/
theorem Hc_JJ (hη : η ∈ MX) (m : ℕ) : Hc η (JJ m) (kz (m+1)) =
    ∫ x, Real.log (ln (m+1) x) ∂η-∫ x, Real.log (ln m x) ∂η := by
  rw [← integral_sub (log_ln_int (m+1) hη) (log_ln_int m hη)]
  refine integral_congr_ae ?_
  filter_upwards [half_share hη m,ae_Xs hη] with x a hx
  rw [a,Real.log_div (ln_pos m hx).ne' (ln_pos (m+1) hx).ne']; ring

end Kol.Sr
#print axioms Kol.Sr.five_six
#print axioms Kol.Sr.Hc_JJ
