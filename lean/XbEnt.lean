import XbMass
import OdFar

/-! exact-birth, Lemma 2, without limits. BB m H is the mean of the logarithm of the number of
m-cells of the type of site 0 in its H-cell; the B(m,d) of the note is BB m (m+d). -/
namespace Kol.Xb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Kol.Sr Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
open Kol.Es (el)
variable {x y : ℤ → Bool} {η : Law}

lemma measurable_NN (n H : ℕ) : Measurable fun x => (NN n H x : ℝ) := by
  classical
  let _ : MeasurableSpace (List Bool) := ⊤
  have k : Measurable (kz n) := measurable_to_countable' fun v => measurableSet_kz_eq n v
  have t (v : List Bool) : Measurable fun y : ℤ → Bool => if tl n y = 0 ∧ kz n y = v then (1:ℝ) else 0 :=
    Measurable.ite ((measurable_tl n (measurableSet_singleton 0)).inter (measurableSet_kz_eq n v))
      measurable_const measurable_const
  have : Measurable fun q : (ℤ → Bool) × ((ℤ × ℤ) × List Bool) =>
      ∑ z ∈ Finset.Ico q.2.1.1 q.2.1.2, if tl n (zsh z q.1) = 0 ∧ kz n (zsh z q.1) = q.2.2 then (1:ℝ) else 0 :=
    measurable_from_prod_countable_left fun p =>
      Finset.measurable_fun_sum (Finset.Ico p.1.1 p.1.2) fun z _ => (t p.2).comp (measurable_zsh z)
  have e := this.comp (measurable_id.prodMk (((measurable_tl H).prodMk (measurable_th H)).prodMk k))
  convert e using 1
  funext x
  rw [NN,Finset.card_filter]; push_cast; rfl

lemma NN_cpl (n H : ℕ) (x : ℤ → Bool) : NN n H (cpl x) = NN n H x := by
  classical
  unfold NN
  rw [tl_cpl,Es.th_cpl]
  congr 1
  refine Finset.filter_congr fun z _ => ?_
  rw [show zsh z (cpl x) = cpl (zsh z x) from rfl,tl_cpl,kz_cpl_iff]

/-- B(m,d) with H = m+d. -/
noncomputable def BB (m H : ℕ) : ℝ := ∫ x, Real.log (NN m H x) ∂nu

lemma BB_row {n H : ℕ} (h : n ≤ H) : ∫ x, Real.log (NN n H (DD x)) ∂nu = BB n H :=
  Es.mean_inv (F := fun x => Real.log (NN n H x)) (measurable_NN n H).log (logN_int h)
    fun x => by rw [NN_cpl]

lemma BB_eq {m H : ℕ} (h : m ≤ H) : BB m H = el H-el m-Hc nu (kz m) (kz H) := by
  have a := copies_eq h
  rw [ENT,Ent_eq nu_mem h] at a
  have b : ∫ x, Real.log (ln H x/ln m x) ∂nu = el H-el m := by
    rw [el,el,← integral_sub (log_ln_int H nu_mem) (log_ln_int m nu_mem)]
    refine integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => ?_)
    exact Real.log_div (ln_pos H hx).ne' (ln_pos m hx).ne'
  rw [b] at a; rw [BB]; linarith

lemma BB_self (m : ℕ) : BB m m = 0 := by
  have := MX.prob nu_mem
  rw [BB_eq le_rfl,Hc_self]; ring

lemma BB_ge (m d : ℕ) : d*gam-Sr.An m ≤ BB m (m+d) := by
  have a := BB_eq (Nat.le_add_right m d)
  have b := theorem_one_a (Nat.le_add_right m d)
  rw [ENT,Ent_eq nu_mem (Nat.le_add_right m d)] at b
  have c := Es.el_add d m
  rw [add_comm d m] at c
  linarith

/-! ### (a): Y does not decrease with the height -/
/-- What the type of the (m+1)-cell still leaves open when the m-type and the H-cell are known. -/
noncomputable def Cc (m H : ℕ) : ℝ := ∫ x, -Real.log (pt (m+1) H (kz (m+1) x) x) ∂nu+
  ∫ x, -Real.log (pt m (m+1) (kz m x) x) ∂nu-∫ x, -Real.log (pt m H (kz m x) x) ∂nu

lemma Hc_next {τ : Type*} {m H : ℕ} (h : m+1 ≤ H) {e : (ℤ → Bool) → τ} (he : Fm e)
    (c : ∀ x ∈ Xs, ∀ z, tl H x ≤ z → z < th H x → e (zsh z x) = e x)
    (d : ∀ x ∈ Xs, ∀ y ∈ Xs, e y = e x → kz H y = kz H x) :
    Hc nu (kz (m+1)) (fun x => (kz m x,e x)) = Cc m H := by
  have := MX.prob nu_mem
  have a := Hc_chain (μ := nu) (fm_kz (m+1)) (fm_kz m) he
  have b := Hc_chain (μ := nu) (fm_kz m) (fm_kz (m+1)) he
  have s : Hc nu (fun x => (kz (m+1) x,kz m x)) e = Hc nu (fun x => (kz m x,kz (m+1) x)) e :=
    Hc_congr (X := univ) (.of_forall fun _ => mem_univ _)
      (fun x _ y _ => by simp only [Prod.mk_inj]; tauto) fun _ _ _ _ => Iff.rfl
  have p := Hc_cell nu_mem h he c d
  have q := Hc_cell nu_mem (by omega : m ≤ H) he c d
  have r := Hc_cell nu_mem (by omega : m ≤ m+1) ((fm_kz (m+1)).pair he)
    (fun x hx z u v => by
      have t := Sr.tile_le h hx
      rw [kz_const (m+1) x hx z u v,c x hx z (by omega) (by omega)])
    (fun x _ y _ k => (Prod.mk_inj.1 k).1)
  rw [Cc]; linarith

lemma BB_diff {m H : ℕ} (h : m+1 ≤ H) :
    BB m H-BB (m+1) H = el (m+1)-el m+Cc m H-∫ x, -Real.log (pt m (m+1) (kz m x) x) ∂nu := by
  rw [BB_eq h,BB_eq (by omega : m ≤ H),
    Hc_cell nu_mem h (fm_kz H) (kz_const H) fun _ _ _ _ k => k,
    Hc_cell nu_mem (by omega : m ≤ H) (fm_kz H) (kz_const H) fun _ _ _ _ k => k,Cc]
  ring

/-- **Lemma 2(a)**, second part, one step. -/
lemma two_a_step {m H : ℕ} (h : m+1 ≤ H) : BB m H-BB (m+1) H ≤ BB m (H+1)-BB (m+1) (H+1) := by
  have := MX.prob nu_mem
  rw [BB_diff h,BB_diff (by omega : m+1 ≤ H+1)]
  have a := Hc_next h ((fm_kz (H+1)).pair (fm_kz H))
    (fun x hx z u v => by
      have t := Sr.tile_le (by omega : H ≤ H+1) hx
      rw [kz_const H x hx z u v,kz_const (H+1) x hx z (by omega) (by omega)])
    (fun x _ y _ k => (Prod.mk_inj.1 k).2)
  have b := Hc_next (by omega : m+1 ≤ H+1) (fm_kz (H+1)) (kz_const (H+1)) fun _ _ _ _ k => k
  have c := Hc_mono (μ := nu) (fm_kz (m+1)) ((fm_kz m).pair (fm_kz (H+1))) (fm_kz H)
  have e : Hc nu (kz (m+1)) (fun x => ((kz m x,kz (H+1) x),kz H x)) =
      Hc nu (kz (m+1)) (fun x => (kz m x,(kz (H+1) x,kz H x))) :=
    Hc_congr (X := univ) (.of_forall fun _ => mem_univ _)
      (fun x _ y _ => by simp only [Prod.mk_inj]; tauto)
      fun x _ y _ => by simp only [Prod.mk_inj]; tauto
  rw [e,a,b] at c
  linarith

/-- **Lemma 2(a)**: Y(m,d) = B(m,d) − B(m+1,d−1) does not decrease in d. -/
theorem two_a {m i H : ℕ} (h : m+1 ≤ i) (k : i ≤ H) :
    BB m i-BB (m+1) i ≤ BB m H-BB (m+1) H := by
  induction H, k using Nat.le_induction with
  | base => exact le_rfl
  | succ H k ih => exact ih.trans (two_a_step (h.trans k))

/-! ### (b): one row up -/
lemma letter_entropy (hη : η ∈ MX) {m H : ℕ} (h : m ≤ H) :
    Hc η l1 (fun x => (kz (H+1) x,addr (m+1) x)) =
      ∫ x, (Real.log (NN m H (DD x))-Real.log (NN (m+1) (H+1) x)) ∂η := by
  have := MX.prob hη
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs hη,W0_pos hη (H+1)] with x hx w
  have g : ∀ x ∈ Xs, ∀ y ∈ Xs, kz (H+1) y = kz (H+1) x → tl (H+1) y = tl (H+1) x →
      y 0 = x 0 ∧ addr (m+1) y = addr (m+1) x := fun x hx y hy k t =>
    (addr_iff_key (m+1) hy hx).2 (key_down (Nat.succ_le_succ h) hy hx k t)
  have a := cnt' hη (H+1) (fun y => addr (m+1) y = addr (m+1) x)
    (fun u hu v hv k t => by rw [(g u hu v hv k t).2]) hx
  have b := cnt' hη (H+1) (fun y => y 0 = x 0 ∧ addr (m+1) y = addr (m+1) x)
    (fun u hu v hv k t => by rw [(g u hu v hv k t).1,(g u hu v hv k t).2]) hx
  have a' : ms η (fun y => (kz (H+1) y,addr (m+1) y)) x =
      NN m H (DD x)*W0 η (H+1) (kz (H+1) x) := by
    rw [NN_row h hx,← a]; unfold ms; congr 1; ext y
    exact Prod.mk_inj.trans and_comm
  have b' : ms η (fun y => (l1 y,(kz (H+1) y,addr (m+1) y))) x =
      NN (m+1) (H+1) x*W0 η (H+1) (kz (H+1) x) := by
    rw [NN_letter h hx,← b]; unfold ms; congr 1; ext y
    change (y 0,(kz (H+1) y,addr (m+1) y)) = (x 0,(kz (H+1) x,addr (m+1) x)) ↔
      (y 0 = x 0 ∧ addr (m+1) y = addr (m+1) x) ∧ kz (H+1) y = kz (H+1) x
    simp only [Prod.mk_inj]; tauto
  have p : (0:ℝ) < NN m H (DD x) := by exact_mod_cast NN_pos h (DD_mem_Xs hx)
  have q : (0:ℝ) < NN (m+1) (H+1) x := by exact_mod_cast NN_pos (Nat.succ_le_succ h) hx
  rw [a',b',mul_div_mul_right _ _ w.ne',Real.log_div q.ne' p.ne']; ring

lemma row_int {m H : ℕ} (h : m ≤ H) : Integrable (fun x => Real.log (NN m H (DD x))) nu := by
  have := MX.prob nu_mem
  have b : ∀ᵐ x ∂nu, ‖Real.log (NN m H (DD x))‖ ≤ H*Real.log 2 := by
    filter_upwards [ae_Xs nu_mem] with x hx
    have hd := DD_mem_Xs hx
    have a := logN_bounds h hd
    rw [Real.norm_eq_abs,abs_of_nonneg a.1]
    refine a.2.trans ?_
    have := log_ln_bounds H hd
    have := log_ln_bounds m hd
    rw [Real.log_div (ln_pos H hd).ne' (ln_pos m hd).ne']; linarith
  exact .of_bound (((measurable_NN m H).comp measurable_DD).log).aestronglyMeasurable _ b

/-- **Lemma 2(b)**: 0 ≤ B(m,d) − B(m+1,d) ≤ ε_m. -/
theorem two_b {m H : ℕ} (h : m ≤ H) : 0 ≤ BB m H-BB (m+1) (H+1) ∧ BB m H-BB (m+1) (H+1) ≤ Sr.eps m := by
  have := MX.prob nu_mem
  have i := (row_int h).sub (logN_int (Nat.succ_le_succ h))
  have e : BB m H-BB (m+1) (H+1) = ∫ ω, Hc (Kp ω) l1 (fun x => (kz (H+1) x,addr (m+1) x)) ∂nu := by
    rw [← BB_row h,BB,← integral_sub (row_int h) (logN_int (Nat.succ_le_succ h))]
    refine (int_comp i).trans (integral_congr_ae ?_)
    filter_upwards [kp_good] with ω g
    exact (letter_entropy g.1 h).symm
  have c : Integrable (fun ω => Hc (Kp ω) l1 (fun x => (kz (H+1) x,addr (m+1) x))) nu := by
    refine (inner_int i).congr ?_
    filter_upwards [kp_good] with ω g
    exact (letter_entropy g.1 h).symm
  rw [e]
  constructor
  · refine integral_nonneg_of_ae ?_
    filter_upwards [kp_good] with ω g
    have := MX.prob g.1
    exact Hc_nonneg
  · rw [eps_eq,int_comp (ls_int m)]
    refine integral_mono_ae c (inner_int (ls_int m)) ?_
    filter_upwards [kp_good,kp_self] with ω g s
    have := MX.prob g.1
    have a := Hc_mono (μ := Kp ω) fm_l1 (fm_addr (m+1)) (fm_kz (H+1))
    have b : Hc (Kp ω) l1 (fun x => (addr (m+1) x,kz (H+1) x)) =
        Hc (Kp ω) l1 (fun x => (kz (H+1) x,addr (m+1) x)) :=
      Hc_congr (X := univ) (.of_forall fun _ => mem_univ _)
        (fun x _ y _ => by simp only [Prod.mk_inj]; tauto)
        fun x _ y _ => by simp only [Prod.mk_inj]; tauto
    rw [b] at a
    exact a.trans (ls_mean s m).ge

/-! ### (c) -/
lemma X_le {m i H : ℕ} (h : m ≤ i) (k : i ≤ H) :
    BB m (i+1)-BB m i ≤ BB m (H+1)-BB m H+Sr.eps m := by
  have a := (two_b h).1
  have b := (two_b (h.trans k)).2
  have c := two_a (show m+1 ≤ i+1 by omega) (Nat.succ_le_succ k)
  linarith

/-- **Lemma 2(c)**: X(m,d) ≥ B(m,d)/d − ε_m, here for d+1. -/
theorem two_c (m d : ℕ) : BB m (m+(d+1))/((d+1:ℕ):ℝ)-Sr.eps m ≤ BB m (m+(d+1))-BB m (m+d) := by
  have s : ∑ i ∈ Finset.range (d+1), (BB m (m+(i+1))-BB m (m+i)) = BB m (m+(d+1)) := by
    rw [Finset.sum_range_sub (fun i => BB m (m+i)),add_zero,BB_self,sub_zero]
  have t := Finset.sum_le_sum fun i (hi : i ∈ Finset.range (d+1)) =>
    X_le (Nat.le_add_right m i) (show m+i ≤ m+d by rw [Finset.mem_range] at hi; omega)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at t
  have u : BB m (m+(d+1)) ≤ ((d+1:ℕ):ℝ)*(BB m (m+(d+1))-BB m (m+d)+Sr.eps m) := by
    exact s.symm.trans_le t
  have p : (0:ℝ) < ((d+1:ℕ):ℝ) := by positivity
  rw [sub_le_iff_le_add,div_le_iff₀ p]; linarith

lemma X_ge (m d : ℕ) : gam-Sr.An m/((d+1:ℕ):ℝ)-Sr.eps m ≤ BB m (m+(d+1))-BB m (m+d) := by
  have a := BB_ge m (d+1)
  have p : (0:ℝ) < ((d+1:ℕ):ℝ) := by positivity
  have b : gam-Sr.An m/((d+1:ℕ):ℝ) ≤ BB m (m+(d+1))/((d+1:ℕ):ℝ) := by
    rw [le_div_iff₀ p,sub_mul,div_mul_cancel₀ _ p.ne']; linarith
  linarith [two_c m d]

/-- The last j levels together (Step 4 of the proof of Theorem 1). -/
theorem last_levels (m d j : ℕ) :
    j*(gam-Sr.An m/((d+1:ℕ):ℝ)-Sr.eps m) ≤ BB m (m+(d+j))-BB m (m+d) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := X_ge m (d+j)
    have b : Sr.An m/((d+j+1:ℕ):ℝ) ≤ Sr.An m/((d+1:ℕ):ℝ) :=
      div_le_div_of_nonneg_left (Sr.An_nonneg m) (by positivity) (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    have c : m+(d+(j+1)) = m+(d+j+1) := by ring
    have e : (((j+1:ℕ)):ℝ) = j+1 := by push_cast; ring
    rw [c,e,add_mul,one_mul]
    linarith

end Kol.Xb
#print axioms Kol.Xb.last_levels
