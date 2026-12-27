import DkWindow
import DkScore

/-! dekking-law, Theorem 6.1(c) in L^p, the entropy of a window, and the limit in Theorem 4.1(d). -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
variable {x y : ℤ → Bool} {w : List Bool}

lemma len_ge : ∀ (n : ℕ) {w : List Bool}, DB.Smooth w → (∀ j < n+2, 2 ≤ (DB.Dw^[j] w).length) →
    (2+(4/3)^n : ℝ) ≤ w.length
  | 0,w,hw,k => by
    have a := len_down hw (k 0 (by omega))
    have b : 2 ≤ (DB.Dw w).length := k 1 (by omega)
    have : 3 ≤ w.length := by omega
    have : (3:ℝ) ≤ w.length := by exact_mod_cast this
    norm_num; linarith
  | n+1,w,hw,k => by
    have a := len_down hw (k 0 (by omega))
    have b := len_ge n (Dek.smooth_Dw hw) fun j hj => k (j+1) (by omega)
    have c : 4*(DB.Dw w).length ≤ 3*w.length+2 := by omega
    have c : 4*((DB.Dw w).length:ℝ) ≤ 3*w.length+2 := by exact_mod_cast c
    rw [pow_succ]; linarith

/-- No smooth word is much rarer than its length allows. -/
theorem score_le (hw : DB.Smooth w) (h : 1 ≤ w.length) :
    -Real.log (m w) ≤ Real.log 2+Real.log 3*(Real.log (2*w.length)/Real.log (4/3)) := by
  obtain ⟨n,a,b⟩ := exists_depth _ w le_rfl hw
  have l1 : (1:ℝ) ≤ w.length := by exact_mod_cast h
  have b1 : ((DB.Dw^[n] w).length:ℝ) ≤ 1 := by exact_mod_cast b
  have g : 1/(2*3^n) ≤ m w := by
    rw [mass hw a b]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have v := neg_le_neg (Real.log_le_log (by positivity) g)
  rw [log_mM] at v
  have l43 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have u : (n:ℝ) ≤ Real.log (2*w.length)/Real.log (4/3) := by
    rw [le_div_iff₀ l43,← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    match n,a with
    | 0,_ => norm_num; linarith
    | 1,a =>
      have : 2 ≤ w.length := a 0 (by norm_num)
      have : (2:ℝ) ≤ w.length := by exact_mod_cast this
      norm_num; linarith
    | k+2,a =>
      have := len_ge k hw a
      rw [pow_add]; norm_num
      have : (0:ℝ) < (4/3)^k := by positivity
      linarith
  have := mul_le_mul_of_nonneg_left u (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  linarith

/-- The constant that bounds −log μ(W_n)/log n for all n ≥ 3. -/
noncomputable def CW : ℝ := Real.log 2+Real.log 3*(3/Real.log (4/3))

lemma log_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  have a : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma win_bound (hx : x ∈ Xs) {n : ℕ} (hn : 3 ≤ n) (a : ℤ) {k : ℕ} (hk : k ≤ 2*n) :
    0 ≤ -Real.log (nu.real (Win x a (a+k)))/Real.log n ∧
    -Real.log (nu.real (Win x a (a+k)))/Real.log n ≤ CW := by
  have L := log_three_le hn
  have len : (wd x a (k+1)).length = k+1 := by simp [wd]
  have sm : DB.Smooth (wd x a (k+1)) := DZ.mem_Lg_Xs.1 (Kol.OM.wd_mem_Lg hx a (k+1))
  have l43 : 0 < Real.log (4/3) := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · refine div_nonneg (neg_nonneg.2 (Real.log_nonpos measureReal_nonneg ?_)) (by linarith)
    exact measureReal_le_one
  · rw [Win_mass,div_le_iff₀ (by linarith)]
    refine (score_le sm (by omega)).trans ?_
    rw [len]
    have a3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have b : (k:ℝ) ≤ 2*n := by exact_mod_cast hk
    have q : Real.log (2*(k+1:ℕ)) ≤ 3*Real.log n := by
      rw [show 3*Real.log n = ((3:ℕ):ℝ)*Real.log n by norm_num,← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      push_cast
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ n-3) (by linarith : (0:ℝ) ≤ n),sq_nonneg ((n:ℝ)-3)]
    have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right q l43.le) l3.le
    unfold CW
    have : Real.log 3*(3*Real.log n/Real.log (4/3)) = Real.log 3*(3/Real.log (4/3))*Real.log n := by ring
    nlinarith

lemma measurable_wd (a : ℤ) (n : ℕ) : Measurable[_,⊤] fun x : ℤ → Bool => wd x a n := by
  have b : Measurable fun x : ℤ → Bool => (fun i : Fin n => x (a+((i:ℕ):ℤ))) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  exact @Measurable.comp _ _ _ _ _ ⊤ (fun f : Fin n → Bool => List.ofFn f) _
    (@Measurable.of_discrete _ _ _ ⊤ _ _) b
lemma measurable_win (a : ℤ) (k : ℕ) : Measurable fun x => nu.real (Win x a (a+k)) := by
  simp only [Win_mass]
  exact @Measurable.comp _ _ _ _ ⊤ _ m _ measurable_from_top (measurable_wd a (k+1))

/-- **Theorem 6.1(c), in every L^p.** -/
theorem window_Lp {A : ℕ → ℤ} {N : ℕ → ℕ} (hN : ∀ n, N n ≤ 2*n)
    (T : ∀ᵐ x ∂nu, Tendsto (fun n : ℕ => -Real.log (nu.real (Win x (A n) (A n+N n)))/Real.log n) atTop
      (𝓝 (Real.log 3/gam))) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => ∫ x, |-Real.log (nu.real (Win x (A n) (A n+N n)))/Real.log n-Real.log 3/gam|^p ∂nu)
      atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := nu) (l := atTop)
    (F := fun (n : ℕ) x => |-Real.log (nu.real (Win x (A n) (A n+N n)))/Real.log n-Real.log 3/gam|^p)
    (f := fun _ => (0:ℝ)) (fun _ => (CW+|Real.log 3/gam|)^p)
    (.of_forall fun n => ((continuous_abs.measurable.comp ((((measurable_win _ _).log.neg).div_const
      _).sub_const _)).pow_const p).aestronglyMeasurable)
    ((eventually_ge_atTop 3).mono fun n hn => by
      filter_upwards [ae_Xs nu_mem] with x hx
      have b := win_bound hx hn (A n) (hN n)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      refine Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans ?_) hp.le
      rw [abs_of_nonneg b.1]; linarith) (integrable_const _)
    (by
      filter_upwards [T] with x a
      have := ((a.sub_const (Real.log 3/gam)).abs).rpow_const (p := p) (Or.inr hp.le)
      simpa [Real.zero_rpow hp.ne'] using this)
  simpa using this

theorem theorem_61c_Lp {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => ∫ x, |-Real.log (nu.real (Win x (-(n:ℤ)) n))/Real.log n-Real.log 3/gam|^p ∂nu)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x, |-Real.log (nu.real (Win x 0 n))/Real.log n-Real.log 3/gam|^p ∂nu)
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x, |-Real.log (nu.real (Win x (-(n:ℤ)) 0))/Real.log n-Real.log 3/gam|^p ∂nu)
      atTop (𝓝 0) := by
  have e1 (n : ℕ) : -(n:ℤ)+((2*n:ℕ):ℤ) = n := by push_cast; ring
  have e2 (n : ℕ) : (0:ℤ)+(n:ℤ) = n := zero_add _
  have e3 (n : ℕ) : -(n:ℤ)+(n:ℤ) = 0 := neg_add_cancel _
  have a := window_Lp (A := fun n => -(n:ℤ)) (N := fun n => 2*n) (fun _ => le_rfl)
    (by simp only [e1]; exact theorem_61c.mono fun x h => h.1) hp
  have b := window_Lp (A := fun _ => 0) (N := fun n => n) (fun _ => by omega)
    (by simp only [e2]; exact theorem_61c.mono fun x h => h.2.1) hp
  have c := window_Lp (A := fun n => -(n:ℤ)) (N := fun n => n) (fun _ => by omega)
    (by simp only [e3]; exact theorem_61c.mono fun x h => h.2.2) hp
  simp only [e1] at a; simp only [e2] at b; simp only [e3] at c
  exact ⟨a,b,c⟩

/-! ### Entropy -/
/-- The entropy of a block of n letters under Dekking's law. -/
noncomputable def ent (n : ℕ) : ℝ := ∑ v : Fin n → Bool, Real.negMulLog (m (List.ofFn v))

lemma ent_eq (a : ℤ) (k : ℕ) : ent (k+1) = ∫ x, -Real.log (nu.real (Win x a (a+k))) ∂nu := by
  have mg : Measurable fun x : ℤ → Bool => fun i : Fin (k+1) => x (a+(i:ℤ)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have e : ∫ x, -Real.log (nu.real (Win x a (a+k))) ∂nu =
      ∫ v, -Real.log (m (List.ofFn v)) ∂(nu.map fun x : ℤ → Bool => fun i : Fin (k+1) => x (a+(i:ℤ))) := by
    rw [integral_map mg.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun x => by simp only [Win_mass]; rfl)
  rw [e,integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_measureReal_apply mg (measurableSet_singleton v),smul_eq_mul]
  have : (fun x : ℤ → Bool => fun i : Fin (k+1) => x (a+(i:ℤ))) ⁻¹' {v} =
      {x | wd x a (List.ofFn v).length = List.ofFn v} := by
    ext x
    simp only [List.length_ofFn]
    exact ⟨fun h => congrArg List.ofFn h,fun h => List.ofFn_injective h⟩
  rw [this,m_at,Real.negMulLog]; ring

/-- The entropy of x_{-n}…x_n is (log 3/γ+o(1)) log n. -/
theorem window_entropy : Tendsto (fun n : ℕ => ent (2*n+1)/Real.log n) atTop (𝓝 (Real.log 3/gam)) := by
  have e1 (n : ℕ) : -(n:ℤ)+((2*n:ℕ):ℤ) = n := by push_cast; ring
  have := tendsto_integral_filter_of_dominated_convergence (μ := nu) (l := atTop)
    (F := fun (n : ℕ) x => -Real.log (nu.real (Win x (-(n:ℤ)) n))/Real.log n)
    (f := fun _ => Real.log 3/gam) (fun _ => CW)
    (.of_forall fun n => by
      have := measurable_win (-(n:ℤ)) (2*n)
      rw [e1] at this
      exact ((this.log.neg).div_const _).aestronglyMeasurable)
    ((eventually_ge_atTop 3).mono fun n hn => by
      filter_upwards [ae_Xs nu_mem] with x hx
      have b := win_bound hx hn (-(n:ℤ)) (le_refl (2*n))
      rw [e1] at b
      rw [Real.norm_eq_abs,abs_of_nonneg b.1]; exact b.2) (integrable_const _)
    (theorem_61c.mono fun x h => h.1)
  simp only [integral_const,probReal_univ,one_smul] at this
  refine this.congr fun n => ?_
  rw [integral_div,ent_eq (-(n:ℤ)),e1]

/-! ### Theorem 4.1(d): the limit -/
lemma pw_wd (x : ℤ → Bool) (n : ℕ) : pw (fun i => x i) n = wd x 0 n := by
  unfold pw wd; simp only [zero_add]

lemma log_succ : Tendsto (fun n : ℕ => Real.log n/Real.log (n+1:ℕ)) atTop (𝓝 1) := by
  have a := Real.tendsto_log_nat_add_one_sub_log
  have b := a.div_atTop ((tendsto_add_atTop_iff_nat 1).2 tendsto_logn)
  have c := b.const_sub 1
  rw [sub_zero] at c
  refine c.congr' ((eventually_ge_atTop 1).mono fun n hn => ?_)
  have p : 0 < Real.log (n+1:ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n+1))
  field_simp
  push_cast; ring

/-- Prefixes of length n have mass n^{-log 3/γ+o(1)}. -/
theorem prefix_mass : ∀ᵐ x ∂mu1,
    Tendsto (fun n : ℕ => -Real.log (m (pw x n))/Real.log n) atTop (𝓝 (Real.log 3/gam)) := by
  have M (n : ℕ) : Measurable fun x : ℕ → Bool => -Real.log (m (pw x n))/Real.log n :=
    ((@Measurable.comp _ _ _ _ ⊤ _ m _ measurable_from_top (measurable_pw n)).log.neg).div_const _
  refine (ae_map_iff meas_right.aemeasurable (measurableSet_tendsto_fun M measurable_const)).2 ?_
  filter_upwards [theorem_61c] with x h
  refine (tendsto_add_atTop_iff_nat 1).1 ?_
  have k := h.2.1.mul log_succ
  rw [mul_one] at k
  refine k.congr' ((eventually_ge_atTop 2).mono fun n hn => ?_)
  have p : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have w := Win_mass x 0 n
  rw [zero_add] at w
  have q := pw_wd x (n+1)
  change _ = -Real.log (m (pw (fun i => x i) (n+1)))/_
  rw [q,w]
  field_simp

/-- **Theorem 4.1(d), last sentence**: the score of the first n letters, divided by log n. -/
theorem score_limit : ∀ᵐ x ∂mu1,
    Tendsto (fun n : ℕ => sc x n/Real.log n) atTop (𝓝 (5/3*Real.log 2/gam)) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have g0 := gam_pos
  filter_upwards [ae_smooth,score_low,score_high,prefix_mass] with x hx lo hi P
  have E : ∀ᶠ n : ℕ in atTop, 0 < Real.log n := tendsto_logn.eventually_gt_atTop 0
  refine squeeze (K := 5*Real.log 2) (by positivity) (fun c c0 hc e e0 => ?_) fun c hc e e0 => ?_
  · have T : Tendsto (fun n : ℕ => ⌊c*Real.log n⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_logn.const_mul_atTop c0)
    have q : c*Real.log 3 < Real.log 3/gam := by rw [lt_div_iff₀ g0]; nlinarith
    have B : ∀ᶠ n : ℕ in atTop, Real.log 2 < (Real.log 3/gam-c*Real.log 3)/2*Real.log n :=
      (tendsto_logn.const_mul_atTop (by linarith)).eventually_gt_atTop _
    by_cases big : 5/3*Real.log 2 ≤ e
    · filter_upwards [E] with n l
      have : 0 ≤ sc x n := by
        have := sc_mono hx (Nat.zero_le n)
        have z : sc x 0 = 0 := by simp [sc,pw,l_nil]
        linarith
      have : (5/3*Real.log 2-e)*(c*Real.log n) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      linarith
    push Not at big
    filter_upwards [T.eventually (lo e e0),P.eventually (lt_mem_nhds (show
      (Real.log 3/gam+c*Real.log 3)/2 < Real.log 3/gam by linarith)),B,E] with n p u b l
    have f := Nat.floor_le (show 0 ≤ c*Real.log n by positivity)
    have f' := (Nat.lt_floor_add_one (c*Real.log n)).le
    set h := ⌊c*Real.log n⌋₊
    have k : m (pw x n) ≤ mM h := by
      rw [lt_div_iff₀ l] at u
      have mp := m_pos (hx n)
      rw [← Real.log_le_log_iff mp (mM_pos h)]
      have := log_mM h
      unfold mM
      have := mul_le_mul_of_nonneg_right f l3.le
      nlinarith
    have r := p n k
    have := mul_le_mul_of_nonneg_left f' (show 0 ≤ 5/3*Real.log 2-e by linarith)
    linarith
  · have c0 : (0:ℝ) < c := pos_of_mul_pos_left (one_pos.trans hc) g0.le
    have T : Tendsto (fun n : ℕ => ⌈c*Real.log n⌉₊) atTop atTop :=
      tendsto_nat_ceil_atTop.comp (tendsto_logn.const_mul_atTop c0)
    have q : Real.log 3/gam < c*Real.log 3 := by rw [div_lt_iff₀ g0]; nlinarith
    let e' := min e (Real.log 2)
    have e1 : 0 < e' := lt_min e0 l2
    filter_upwards [T.eventually (hi e' e1),P.eventually (gt_mem_nhds q),E] with n p u l
    have f := Nat.le_ceil (c*Real.log n)
    have f' := (Nat.ceil_lt_add_one (show 0 ≤ c*Real.log n by positivity)).le
    set h := ⌈c*Real.log n⌉₊
    have k : mM h < m (pw x n) := by
      rw [div_lt_iff₀ l] at u
      rw [← Real.log_lt_log_iff (mM_pos h) (m_pos (hx n))]
      have := log_mM h
      unfold mM
      have := mul_le_mul_of_nonneg_right f l3.le
      nlinarith
    have r := p n k
    have := mul_le_mul_of_nonneg_left f' (show 0 ≤ 5/3*Real.log 2+e' by linarith)
    have a1 : e' ≤ e := min_le_left _ _
    have a2 : e' ≤ Real.log 2 := min_le_right _ _
    have := mul_le_mul_of_nonneg_right a1 (show 0 ≤ c*Real.log n by positivity)
    linarith

end Kol.Dk
#print axioms Kol.Dk.theorem_61c_Lp
#print axioms Kol.Dk.window_entropy
#print axioms Kol.Dk.score_limit
