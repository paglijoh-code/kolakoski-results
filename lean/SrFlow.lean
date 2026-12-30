import SrGrow

/-! short-returns, Corollary D, and the remark on the binary entropy of the two halves. The height h of
the note is m+1. -/
namespace Kol.Sr
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Dk Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl)
variable {x y : ℤ → Bool} {η : Law}

/-- λ(1−λ)Δ², with Δ = 0 below the letter 1. -/
noncomputable def wt (n m : ℕ) (x : ℤ → Bool) : ℝ := lam m x*(1-lam m x)*Del n m x^2

lemma meas_two (m : ℕ) : MeasurableSet {x | Two m x} :=
  measurableSet_lt ((measurable_th m).comp (measurable_s0 m)) ((measurable_th _).sub (measurable_tl _))
lemma measurable_lam (m : ℕ) : Measurable (lam m) :=
  ((measurable_ln m).comp (measurable_s0 m)).div (measurable_ln _)
lemma measurable_Del (n m : ℕ) : Measurable (Del n m) := by
  classical
  unfold Del
  refine Measurable.ite (meas_two m) ((Finset.measurable_fun_sum _ fun v _ => ?_).div_const _) measurable_const
  exact (((measurable_pt n m v).comp (measurable_s0 m)).sub
    ((measurable_pt n m v).comp (measurable_s1 m))).abs
lemma Del_nonneg (n m : ℕ) (x : ℤ → Bool) : 0 ≤ Del n m x := by
  unfold Del; split_ifs
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  · exact le_rfl
lemma lam_bounds (m : ℕ) (hx : x ∈ Xs) : 0 < lam m x ∧ lam m x ≤ 1 := by
  obtain ⟨X0,-,t0,p,q,-⟩ := places m hx
  have a := ln_pos m X0
  have b := ln_pos (m+1) hx
  refine ⟨div_pos a b,(div_le_one b).2 ?_⟩
  unfold ln; rw [t0]; exact_mod_cast (by omega : th m (s0 m x)-0 ≤ th (m+1) x-tl (m+1) x)
lemma wt_nonneg (n m : ℕ) (hx : x ∈ Xs) : 0 ≤ wt n m x := by
  obtain ⟨a,b⟩ := lam_bounds m hx
  exact mul_nonneg (mul_nonneg a.le (sub_nonneg.2 b)) (sq_nonneg _)

lemma wt_int {n m : ℕ} (h : n ≤ m) : Integrable (wt n m) nu := by
  refine (inf_int nu_mem h).mono' (((measurable_lam m).mul (measurable_const.sub (measurable_lam m))).mul
    ((measurable_Del n m).pow_const 2)).aestronglyMeasurable ((ae_Xs nu_mem).mono fun x hx => ?_)
  have a := wt_nonneg n m hx
  have b := (inf_bounds h hx).1
  rw [Real.norm_eq_abs,abs_of_nonneg a]
  unfold wt at a ⊢; linarith

/-- **(5.7)**, the lower bound, in nats. -/
lemma wt_le {n m : ℕ} (h : n ≤ m) : 2*∫ x, wt n m x ∂nu ≤ Inf nu n m := by
  rw [Inf_mean nu_mem h,← integral_const_mul]
  exact integral_mono_ae ((wt_int h).const_mul 2) (inf_int nu_mem h) ((ae_Xs nu_mem).mono fun x hx =>
    (inf_bounds h hx).1)
/-- **(5.7)**, the upper bound, in nats. -/
lemma le_Del {n m : ℕ} (h : n ≤ m) : Inf nu n m ≤ (∫ x, Del n m x ∂nu)*Real.log 2 := by
  have b : ∀ᵐ x ∂nu, ‖Del n m x‖ ≤ 1 := (ae_Xs nu_mem).mono fun x hx => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Del_nonneg n m x)]
    obtain ⟨X0,X1,-⟩ := places m hx
    unfold Del; split_ifs
    · rw [div_le_one two_pos,← one_add_one_eq_two,← pt_sum n m X0]
      nth_rw 2 [← (pt_sum n m X1).trans (pt_sum n m X0).symm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (pt_nonneg n m v X0),abs_of_nonneg (pt_nonneg n m v X1)]
    · exact zero_le_one
  rw [Inf_mean nu_mem h,← integral_mul_const]
  exact integral_mono_ae (inf_int nu_mem h) ((Integrable.of_bound
    (measurable_Del n m).aestronglyMeasurable _ b).mul_const _) ((ae_Xs nu_mem).mono fun x hx =>
      (inf_bounds h hx).2)

/-- **Corollary D(a)**, for the information. -/
theorem corollary_D_a {c : ℝ} (h : ∃ᶠ n : ℕ in atTop,
    c ≤ (∑ m ∈ Finset.Ico n (2*n), Inf nu n m/Real.log 2)/n) : c ≤ bal := by
  refine corollary_seven (H := fun n => 2*n) (fun n => by omega)
    ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  rintro n ⟨k,p⟩
  rw [five_six (by omega : n ≤ 2*n),Finset.sum_div]
  exact (le_div_iff₀ (Nat.cast_pos.2 p)).1 k

/-- **Corollary D(a)**, for λ(1−λ)Δ². -/
theorem corollary_D_a' {c : ℝ} (hc : 0 < c) (h : ∃ᶠ n : ℕ in atTop,
    c ≤ (∑ m ∈ Finset.Ico n (2*n), ∫ x, wt n m x ∂nu)/n) :
    0 < bal ∧ ∃ η, Gd η ∧ η.map cpl = η := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have p : 0 < bal := (div_pos (mul_pos two_pos hc) l).trans_le <| corollary_D_a <| h.mono fun n k => by
    rw [← Finset.sum_div,div_right_comm]
    refine div_le_div_of_nonneg_right ?_ l.le
    refine (mul_le_mul_of_nonneg_left k two_pos.le).trans ?_
    rw [← mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m hm => wt_le (Finset.mem_Ico.1 hm).1)
      (Nat.cast_nonneg n)
  exact ⟨p,bal_exists p⟩

/-- **Corollary D(b)**, the mean of λ(1−λ)Δ². -/
theorem corollary_D_b (h : bal = 0) {R : ℕ} (hR : 2 ≤ R) :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Ico n (R*n), ∫ x, wt n m x ∂nu)/(((R:ℝ)-1)*n)) atTop (𝓝 0) := by
  have t := proposition_six.2.2.2.2.2
  rw [h,zero_mul] at t
  have R1 : (1:ℝ) ≤ (R:ℝ)-1 := by have : (2:ℝ) ≤ R := by exact_mod_cast hR
                                  linarith
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun m _ => integral_nonneg_of_ae
    ((ae_Xs nu_mem).mono fun x hx => wt_nonneg n m hx)) (by positivity)) (fun n => ?_) t
  have le : n ≤ R*n := Nat.le_mul_of_pos_left n (by omega)
  have a : ∑ m ∈ Finset.Ico n (R*n), ∫ x, wt n m x ∂nu ≤ An n := by
    refine le_trans ?_ (theorem_one_a le)
    rw [five_six le]
    refine Finset.sum_le_sum fun m hm => ?_
    have := wt_le (Finset.mem_Ico.1 hm).1
    have : 0 ≤ ∫ x, wt n m x ∂nu := integral_nonneg_of_ae ((ae_Xs nu_mem).mono fun x hx => wt_nonneg n m hx)
    linarith
  rcases Nat.eq_zero_or_pos n with z | z
  · simp [z]
  have z : (0:ℝ) < n := Nat.cast_pos.2 z
  exact div_le_div₀ (An_nonneg n) a z (le_mul_of_one_le_left z.le R1)

/-- **Corollary D(b)**, the event: a cell with two halves of share at least ε whose n-types differ by at
least ε in total variation. -/
theorem corollary_D_b' (h : bal = 0) {R : ℕ} (hR : 2 ≤ R) {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1/2) :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Ico n (R*n),
      nu.real {x | Two m x ∧ ε ≤ lam m x ∧ lam m x ≤ 1-ε ∧ ε ≤ Del n m x})/(((R:ℝ)-1)*n)) atTop (𝓝 0) := by
  have d : 0 < ε^3*(1-ε) := mul_pos (pow_pos e0 3) (by linarith)
  have t := (corollary_D_b h hR).const_mul (ε^3*(1-ε))⁻¹
  rw [mul_zero] at t
  have R1 : (0:ℝ) ≤ (R:ℝ)-1 := by have : (2:ℝ) ≤ R := by exact_mod_cast hR
                                  linarith
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun m _ => measureReal_nonneg)
    (by positivity)) (fun n => ?_) t
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_) (by positivity)
  have ms : MeasurableSet {x | Two m x ∧ ε ≤ lam m x ∧ lam m x ≤ 1-ε ∧ ε ≤ Del n m x} :=
    (meas_two m).inter ((measurableSet_le measurable_const (measurable_lam m)).inter
      ((measurableSet_le (measurable_lam m) measurable_const).inter
        (measurableSet_le measurable_const (measurable_Del n m))))
  rw [← div_eq_inv_mul,le_div_iff₀ d,← smul_eq_mul,← integral_indicator_const _ ms]
  refine integral_mono_ae ((integrable_const _).indicator ms) (wt_int (Finset.mem_Ico.1 hm).1)
    ((ae_Xs nu_mem).mono fun x hx => indicator_apply_le' (fun q => ?_) fun _ => wt_nonneg n m hx)
  obtain ⟨-,a,b,c⟩ := q
  have u : ε*(1-ε) ≤ lam m x*(1-lam m x) := by nlinarith
  have v : ε^2 ≤ Del n m x^2 := pow_le_pow_left₀ e0.le c 2
  calc ε^3*(1-ε) = ε*(1-ε)*ε^2 := by ring
    _ ≤ wt n m x := mul_le_mul u v (sq_nonneg _) ((mul_pos e0 (by linarith)).le.trans u)

/-- 𝔼 log(L_{Rn}/L_n) = γ(R−1)n+o(n). -/
lemma growth_gap (R : ℕ) : Tendsto (fun n : ℕ =>
    (∫ x, Real.log (ln (R*n) x) ∂nu-∫ x, Real.log (ln n x) ∂nu)/n) atTop (𝓝 (gam*((R:ℝ)-1))) := by
  rcases Nat.eq_zero_or_pos R with z | z
  · subst z
    refine (growth_mean.const_mul (-1)).congr' ?_ |>.trans (by norm_num)
    filter_upwards with n
    simp only [zero_mul,Dk.ln_zero,Real.log_one,integral_zero]; ring
  have a : Tendsto (fun n : ℕ => R*n) atTop atTop := tendsto_id.const_mul_atTop' z
  have b := ((growth_mean.comp a).const_mul (R:ℝ)).sub growth_mean
  rw [show gam*((R:ℝ)-1) = R*gam-gam by ring]
  refine b.congr fun n => ?_
  have : (R:ℝ) ≠ 0 := (Nat.cast_pos.2 z).ne'
  simp only [Function.comp,Nat.cast_mul]
  rcases Nat.eq_zero_or_pos n with y | y
  · simp [y]
  have : (n:ℝ) ≠ 0 := (Nat.cast_pos.2 y).ne'
  field_simp

/-- S_n: the mean over n < h ≤ 2n of the probability that the n-type of site 0 is in both halves. -/
noncomputable def SS (n : ℕ) : ℝ := (∑ m ∈ Finset.Ico n (2*n), nu.real {x | Both n m x})/n

lemma SS_nonneg (n : ℕ) : 0 ≤ SS n :=
  div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg n)
lemma SS_le (n : ℕ) : SS n ≤ 1 := by
  refine div_le_one_of_le₀ ((Finset.sum_le_sum fun _ _ => measureReal_le_one).trans ?_) (Nat.cast_nonneg n)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one]; exact Nat.cast_le.2 (by omega)

/-- **Corollary D(c)**. -/
theorem corollary_D_c {c : ℝ} (h : ∃ᶠ n in atTop, SS n ≤ c) : gam-c*Real.log 2 ≤ bal*Real.log 2 := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have t := proposition_six.2.2.2.2.2.sub (growth_gap 2)
  have := ge_of_tendsto_of_frequently (b := -(c*Real.log 2)) t
    ((h.and_eventually (eventually_gt_atTop 0)).mono ?_)
  · push_cast at this; linarith
  rintro n ⟨k,p⟩
  have p : (0:ℝ) < n := Nat.cast_pos.2 p
  have le : n ≤ 2*n := by omega
  have a := theorem_one_a le
  rw [five_six le] at a
  have b := (Finset.sum_le_sum fun m hm => Inf_both nu_mem (Finset.mem_Ico.1 hm).1).trans a
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,
    Finset.sum_Ico_sub (fun m => ∫ x, Real.log (ln m x) ∂nu) le] at b
  have c' := (div_le_iff₀ p).1 k
  have := mul_le_mul_of_nonneg_right c' l.le
  rw [← sub_div,le_div_iff₀ p]
  linarith

theorem corollary_D_liminf : gam-liminf SS atTop*Real.log 2 ≤ bal*Real.log 2 := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_of_forall_pos_le_add fun ε e => ?_
  have f := frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le _ (x := 1) SS_le)
    (lt_add_of_pos_right (liminf SS atTop) (div_pos e l))
  have := corollary_D_c (f.mono fun n k => k.le)
  rw [add_mul,div_mul_cancel₀ _ l.ne'] at this; linarith

theorem corollary_D_exists (h : liminf SS atTop < 0.5849) : 0 < bal ∧ ∃ η, Gd η ∧ η.map cpl = η := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a := corollary_D_liminf
  have b := gam_dec
  have c := mul_lt_mul_of_pos_right h l
  have p : 0 < bal := pos_of_mul_pos_left (show 0 < bal*Real.log 2 by linarith) l.le
  exact ⟨p,bal_exists p⟩
theorem corollary_D_ergodic (h : liminf SS atTop < 0.1819) : 27/67 < bal := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have a := corollary_D_liminf
  have b := gam_dec
  have c := mul_lt_mul_of_pos_right h l
  by_contra d
  have := mul_le_mul_of_nonneg_right (not_lt.1 d) l.le
  linarith

/-! ### The binary entropy of λ -/
/-- Site 0 lies below the letter 2 of height m+1 exactly if its cell has two halves. -/
lemma two_iff (m : ℕ) (hx : x ∈ Xs) : Two m x ↔ DD^[m+1] x 0 = true := by
  have hy := it_Xs m hx
  have hN := noTri_of_mem_Xs hy
  have r1 := rs_one (noTri_hd hN) (isRS_hd hN)
  have t := tl_nonpos_th_pos (m+1) hx
  obtain ⟨-,-,-,p,q,r⟩ := places m hx
  have mo := En_mono m hx
  have e0 : tl (m+1) x = Dk.En m x (st (DD^[m] x)) := tl_succ m x
  have e1 := th_succ m x
  have e2 : th m (s0 m x) = Dk.En m x (st (DD^[m] x)+1)-tl (m+1) x := by
    unfold s0
    rw [← En_one,En_zsh m hx (i := st (DD^[m] x)) ⟨e0.ge,by rw [e0]; exact mo (lt_add_one _)⟩]
  unfold Two
  rw [e2,e1,sub_lt_sub_iff_right,mo.lt_iff_lt,add_lt_add_iff_left,r1,Function.iterate_succ_apply']
  change _ ↔ Dz (hd (DD^[m] x)) 0 = true
  unfold Dz
  rw [rs_zero,zero_add,decide_eq_true_iff]
  split_ifs with h <;> simp [h]

lemma two_mass (m : ℕ) : nu.real {x | Two m x} = 2/3 := by
  have a : nu.real {x | Two m x} = nu.real (DD^[m+1] ⁻¹' at0 true) :=
    measureReal_congr ((ae_Xs nu_mem).mono fun x hx => two_iff m hx)
  have b : nu.real (DD^[m+1] ⁻¹' at0 true) = np.real (DD^[m] ⁻¹' at0 true) := by
    rw [np,map_measureReal_apply measurable_DD ((measurable_DD.iterate m) (meas_at0 true))]; rfl
  have c : np.real (DD^[m] ⁻¹' at0 true) = np.real (at0 true) :=
    (np_mp.iterate m).measureReal_preimage (meas_at0 true).nullMeasurableSet
  have l : nu.real (at0 true) = 1/2 := by
    rw [← m_letter true,Dk.m]; congr 1; ext x; simp [cyl,wd_one,at0]
  rw [a,b,c,np_apply (meas_at0 true),inter_self,l]; norm_num

/-- h₂(λ), in nats, and 0 below the letter 1. -/
noncomputable def hl (m : ℕ) : (ℤ → Bool) → ℝ := {y | Two m y}.indicator fun x => Real.binEntropy (lam m x)

lemma hl_mean (m : ℕ) : ∫ x, hl m x ∂nu = ∫ x, Real.log (ln (m+1) x) ∂nu-∫ x, Real.log (ln m x) ∂nu := by
  rw [← integral_sub (log_ln_int (m+1) nu_mem) (log_ln_int m nu_mem),
    ← integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => lg_eq m hx),
    ← avg_mean nu_mem (m+1) (measurable_lg m) fun x hx => lg_abs m hx]
  refine integral_congr_ae ((ae_Xs nu_mem).mono fun x hx => ?_)
  by_cases w : Two m x
  · obtain ⟨X0,X1,t0,p,q,r⟩ := places m hx
    obtain ⟨t1,-⟩ := r w
    obtain ⟨g0,g1⟩ := lg_half m hx w
    rw [hl,indicator_of_mem (s := {y | Two m y}) w,(split_two m hx w _).1,
      avg_const m X0 fun z a b => g0 z (by omega) b,avg_const m X1 fun z a b => g1 z (by omega) b,
      Real.binEntropy,Real.log_inv,Real.log_inv]
  · rw [hl,indicator_of_notMem (s := {y | Two m y}) w]
    exact (avg_const (m+1) hx fun z a b => lg_one m (zsh_mem_Xs hx z) fun c =>
      w ((two_zsh m hx ⟨a,b⟩).1 c)).symm

/-- The mean of h₂(λ), in bits, over the cells below the letter 2 and the heights n < h ≤ Rn tends to
(3/2)α, and this is more than 0.877. -/
theorem halves_entropy {R : ℕ} (hR : 2 ≤ R) :
    Tendsto (fun n : ℕ => (∑ m ∈ Finset.Ico n (R*n),
      ((∫ x in {y | Two m y}, Real.binEntropy (lam m x) ∂nu)/nu.real {x | Two m x})/Real.log 2)/
        (((R:ℝ)-1)*n)) atTop (𝓝 (3/2*(gam/Real.log 2))) ∧
    0.877 < 3/2*(Real.log (3/2)/Real.log 2) ∧ 3/2*(Real.log (3/2)/Real.log 2) ≤ 3/2*(gam/Real.log 2) := by
  have l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have R1 : (R:ℝ)-1 ≠ 0 := by have : (2:ℝ) ≤ R := by exact_mod_cast hR
                              linarith
  refine ⟨?_,?_,?_⟩
  · have t := (growth_gap R).const_mul (3/2/Real.log 2/((R:ℝ)-1))
    have e : 3/2/Real.log 2/((R:ℝ)-1)*(gam*((R:ℝ)-1)) = 3/2*(gam/Real.log 2) := by field_simp
    rw [e] at t
    refine t.congr fun n => ?_
    have le : n ≤ R*n := Nat.le_mul_of_pos_left n (by omega)
    have s (m : ℕ) : ((∫ x in {y | Two m y}, Real.binEntropy (lam m x) ∂nu)/nu.real {x | Two m x})/
        Real.log 2 = 3/2/Real.log 2*(∫ x, Real.log (ln (m+1) x) ∂nu-∫ x, Real.log (ln m x) ∂nu) := by
      rw [← integral_indicator (meas_two m),two_mass]
      change ((∫ x, hl m x ∂nu)/_)/_ = _
      rw [hl_mean]; field_simp
    rw [Finset.sum_congr rfl fun m _ => s m,← Finset.mul_sum,
      Finset.sum_Ico_sub (fun m => ∫ x, Real.log (ln m x) ∂nu) le]
    rw [mul_div_mul_comm]
  · have b := Real.log_two_lt_d9
    have c := Real.log_three_gt_d9
    rw [log_ratio,← mul_div_assoc,lt_div_iff₀ l]; linarith
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right gam_ge l.le) (by norm_num)

end Kol.Sr
#print axioms Kol.Sr.corollary_D_a'
#print axioms Kol.Sr.corollary_D_b'
#print axioms Kol.Sr.corollary_D_ergodic
#print axioms Kol.Sr.halves_entropy
