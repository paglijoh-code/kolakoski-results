import TowLyap

/-! # One ray of the Kolakoski recursion: Theorem 6(c)

`results/measures/one-ray`, Section 5: U_∞ = 0 if and only if the averages of the squared biases tend to zero on
almost every ray. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory

/-- The average of the squared biases of the first n rows. -/
noncomputable def Av (n : ℕ) (v : R) : ℝ := (∑ r ∈ Finset.range n, db r v ^ 2) / n

lemma measurable_Av (n : ℕ) : Measurable (Av n) :=
  (Finset.measurable_fun_sum _ fun r _ => (measurable_db r).pow_const 2).div_const _

lemma db_sq_le (r : ℕ) (v : R) : db r v ^ 2 ≤ 1 := by
  have := db_abs r v; rw [← sq_abs]; nlinarith [abs_nonneg (db r v)]

lemma db_sq_int (r : ℕ) : Integrable (fun v => db r v ^ 2) nm :=
  Integrable.of_bound ((measurable_db r).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact db_sq_le r v)

lemma Av_nonneg (n : ℕ) (v : R) : 0 ≤ Av n v := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
lemma Av_le (n : ℕ) (v : R) : Av n v ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg n)
  have := Finset.sum_le_sum (s := Finset.range n) fun r _ => db_sq_le r v
  simpa using this

lemma Av_int (n : ℕ) : ∫ v, Av n v ∂nm = (∑ r ∈ Finset.range n, Em r) / n := by
  unfold Av
  rw [integral_div, integral_finsetSum _ fun r _ => db_sq_int r]; rfl

lemma ces {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (∑ r ∈ Finset.range n, u r) / n) atTop (𝓝 l) :=
  h.cesaro.congr fun n => by rw [div_eq_inv_mul]

/-- The easy half. -/
theorem six_c_easy (h : ∀ᵐ v ∂nm, Tendsto (fun n => Av n v) atTop (𝓝 0)) : Ui = 0 := by
  have h1 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (measurable_Av n).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun v => by rw [Real.norm_of_nonneg (Av_nonneg n v)]; exact Av_le n v) h
  rw [integral_zero] at h1
  exact tendsto_nhds_unique ((ces Em_lim).congr fun n => (Av_int n).symm) h1

/-! ### The growth rate is log (3/2) if U_∞ = 0 -/

lemma db_mean (n : ℕ) : ∫ v, db (n + 1) v ∂nm = Em (n + 1) / 3 := by
  have hd : DepN n fun v => db (n + 1) v ^ 2 / 3 := fun v w e => by
    beta_reduce
    rcases Bool.eq_or_eq_not (v n) (w n) with g | g
    · rw [db_dep (n + 1) v w fun k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
        · exact e k h
        · exact g]
    · rw [db_dep (n + 1) v (flp n w) fun k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
        · rw [flp_agr n w k h]; exact e k h
        · rw [flp_self]; exact g, db_flp, neg_sq]
  have := step_nm hd (db_dep (n + 1)) (fun v => by
    have r1 := ratio (n + 1) v
    have r2 := ratio (n + 1) (flp n v)
    have p1 := LL_real_pos (n + 1) v
    rw [div_eq_iff p1.ne'] at r1
    rw [div_eq_iff (LL_real_pos _ _).ne', db_flp, LL_succ_congr (flp_agr n v)] at r2
    rw [show n + 2 = n + 1 + 1 from rfl, r1, r2, db_flp]; ring) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, integral_div] at this
  exact this.symm

lemma log_step (n : ℕ) (v : R) : Real.log (LL (n + 1) v) ≤ Real.log (LL n v) + (Real.log (3 / 2) + db n v / 3) := by
  have r := ratio n v
  have b := abs_le.1 (db_abs n v)
  rw [div_eq_iff (LL_real_pos n v).ne'] at r
  have e : (3 / 2 + db n v / 2 : ℝ) = 3 / 2 * (1 + db n v / 3) := by ring
  rw [r, Real.log_mul (by linarith) (LL_real_pos n v).ne', e, Real.log_mul (by norm_num) (by linarith)]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + db n v / 3 by linarith)
  linarith

lemma log_dep_int (n : ℕ) : Integrable (fun v => Real.log (LL n v)) nm :=
  Integrable.of_bound (Real.measurable_log.comp (measurable_LL n)).aestronglyMeasurable n (ae_of_all _ fun v => by
    rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast one_le_LL n v))]; exact log_two_pow n v)

lemma db_int (n : ℕ) : Integrable (db n) nm := (db_dep n).integrable

lemma log_mean (n : ℕ) : ∫ v, Real.log (LL (n + 1) v) ∂nm ≤ 1 + n * Real.log (3 / 2) + ∑ r ∈ Finset.range (n + 1), Em r := by
  have em (r : ℕ) : 0 ≤ Em r := integral_nonneg fun v => sq_nonneg _
  induction n with
  | zero =>
    have : ∀ v, Real.log (LL (0 + 1) v) = Real.log 2 := fun v => by rw [Nat.zero_add, LL_one]; rfl
    simp only [this, integral_const, probReal_univ, one_smul]
    have := Real.log_two_lt_d9
    have := em 0
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    have i3 : Integrable (fun v => Real.log (3 / 2) + db (n + 1) v / 3) nm := (integrable_const _).add ((db_int (n + 1)).div_const 3)
    have h1 := integral_mono (log_dep_int (n + 1 + 1)) ((log_dep_int (n + 1)).add i3) fun v => log_step (n + 1) v
    have e1 : ∫ v, (Real.log (LL (n + 1) v) + (Real.log (3 / 2) + db (n + 1) v / 3)) ∂nm = _ := integral_add (log_dep_int (n + 1)) i3
    have e2 : ∫ v, (Real.log (3 / 2) + db (n + 1) v / 3) ∂nm = _ := integral_add (integrable_const _) ((db_int (n + 1)).div_const 3)
    rw [integral_const, probReal_univ, one_smul, integral_div, db_mean] at e2
    simp only [Pi.add_apply] at h1
    rw [e1, e2] at h1
    rw [Finset.sum_range_succ]
    have := em (n + 1)
    push_cast
    linarith

/-- If U_∞ = 0, the growth rate is at most log (3/2). -/
lemma lyap_le (h : Ui = 0) {l : ℝ} (hl : ∀ᵐ v ∂nm, Tendsto (fun n : ℕ => Real.log (LL n v) / n) atTop (𝓝 l)) :
    l ≤ Real.log (3 / 2) := by
  have h1 := tendsto_integral_of_dominated_convergence (F := fun (n : ℕ) v => Real.log (LL n v) / n) (fun _ => (1 : ℝ))
    (fun n => ((Real.measurable_log.comp (measurable_LL n)).div_const _).aestronglyMeasurable) (integrable_const 1)
    (fun n => ae_of_all _ fun v => by
      rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast one_le_LL n v)) (Nat.cast_nonneg n))]
      exact div_le_one_of_le₀ (log_two_pow n v) (Nat.cast_nonneg n)) hl
  rw [integral_const, probReal_univ, one_smul] at h1
  have hc := (tendsto_add_atTop_iff_nat 1).2 (ces Em_lim)
  rw [h] at hc
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h3 := ((tendsto_const_nhds (x := Real.log (3 / 2))).add h2).add hc
  rw [add_zero, add_zero] at h3
  refine le_of_tendsto_of_tendsto' ((tendsto_add_atTop_iff_nat 1).2 h1) h3 fun n => ?_
  have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [integral_div]
  push_cast
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne', div_mul_cancel₀ _ p.ne']
  have : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  linarith [log_mean n]

/-! ### The exponential supermartingale -/

/-- The sum of the squared biases of the rows 1, …, n. -/
noncomputable def Sq (n : ℕ) (v : R) : ℝ := ∑ r ∈ Finset.range n, db (r + 1) v ^ 2
/-- The product of (1 + d_r/3)^{-1/2} exp (d_r²/72). -/
noncomputable def Pq : ℕ → R → ℝ
  | 0, _ => 1
  | n + 1, v => Pq n v * (Real.exp (db (n + 1) v ^ 2 / 72) / √(1 + db (n + 1) v / 3))

lemma Pq_nonneg (n : ℕ) (v : R) : 0 ≤ Pq n v := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => rw [Pq]; positivity

lemma Pq_dep (n : ℕ) : DepN n (Pq n) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih => intro v w e; rw [Pq, Pq, ih v w (e.mono n.le_succ), db_dep _ v w e]

lemma root_ineq {x : ℝ} (h : |x| ≤ 1) : Real.exp (x ^ 2 / 72) * (√(1 + x / 3) + √(1 - x / 3)) ≤ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have a : 0 ≤ 1 + x / 3 := by linarith
  have b : 0 ≤ 1 - x / 3 := by linarith
  have s1 : √(1 + x / 3) + √(1 - x / 3) ≤ 2 * (1 - x ^ 2 / 72) := by
    refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
    have p1 := Real.sq_sqrt a
    have p2 := Real.sq_sqrt b
    have p3 : √(1 + x / 3) * √(1 - x / 3) ≤ 1 - x ^ 2 / 18 := by
      rw [← Real.sqrt_mul a]
      refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
      nlinarith [sq_nonneg (x ^ 2)]
    nlinarith [sq_nonneg (x ^ 2)]
  have s2 : 1 - x ^ 2 / 72 ≤ Real.exp (-(x ^ 2 / 72)) := by linarith [Real.add_one_le_exp (-(x ^ 2 / 72))]
  calc _ ≤ Real.exp (x ^ 2 / 72) * (2 * Real.exp (-(x ^ 2 / 72))) := by gcongr; linarith
    _ = 2 := by rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma Pq_mean (n : ℕ) : ∫ v, Pq n v ∂nm ≤ 1 := by
  induction n with
  | zero => simp [Pq]
  | succ n ih =>
    refine le_trans ?_ ih
    let f : R → ℝ := fun v => Pq n v * (Real.exp (db (n + 1) v ^ 2 / 72) * (√(1 + db (n + 1) v / 3) + √(1 - db (n + 1) v / 3)) / 2)
    have hf : DepN n f := fun v w e => by
      rcases Bool.eq_or_eq_not (v n) (w n) with g | g
      · have := db_dep (n + 1) v w fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
          · exact e k h
          · exact g
        simp only [f, this, Pq_dep n v w e]
      · have := db_dep (n + 1) v (flp n w) fun k hk => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
          · rw [flp_agr n w k h]; exact e k h
          · rw [flp_self]; exact g
        rw [db_flp] at this
        simp only [f, this, Pq_dep n v w e, neg_sq, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
        rw [add_comm (√(1 - _))]
    have h1 := step_nm hf (Pq_dep (n + 1)) (fun v => by
      have r1 := ratio (n + 1) v
      have r2 := ratio (n + 1) (flp n v)
      have p1 := LL_real_pos (n + 1) v
      rw [div_eq_iff p1.ne'] at r1
      rw [div_eq_iff (LL_real_pos _ _).ne', db_flp, LL_succ_congr (flp_agr n v)] at r2
      have b := abs_le.1 (db_abs (n + 1) v)
      have a1 : 0 < 1 + db (n + 1) v / 3 := by linarith
      have a2 : 0 < 1 - db (n + 1) v / 3 := by linarith
      have q1 := Real.sq_sqrt a1.le
      have q2 := Real.sq_sqrt a2.le
      have s1 := Real.sqrt_pos.2 a1
      have s2 := Real.sqrt_pos.2 a2
      rw [show n + 2 = n + 1 + 1 from rfl, r1, r2, Pq, Pq, db_flp, neg_sq, Pq_dep n _ _ (flp_agr n v), neg_div,
        neg_div, ← sub_eq_add_neg, ← sub_eq_add_neg]
      have t1 : (3 / 2 + db (n + 1) v / 2 : ℝ) = 3 / 2 * √(1 + db (n + 1) v / 3) ^ 2 := by rw [q1]; ring
      have t2 : (3 / 2 - db (n + 1) v / 2 : ℝ) = 3 / 2 * √(1 - db (n + 1) v / 3) ^ 2 := by rw [q2]; ring
      rw [t1, t2]
      simp only [f]
      field_simp) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h1
    rw [← h1]
    refine integral_mono hf.integrable (Pq_dep n).integrable fun v => ?_
    have := root_ineq (db_abs (n + 1) v)
    exact mul_le_of_le_one_right (Pq_nonneg n v) (by linarith)

lemma Pq_eq (n : ℕ) (v : R) : Pq n v = Real.exp (Sq n v / 72 - Real.log (lr n v) / 2) := by
  induction n with
  | zero => simp [Pq, Sq, lr_zero]
  | succ n ih =>
    have b := abs_le.1 (db_abs (n + 1) v)
    have a1 : 0 < 1 + db (n + 1) v / 3 := by linarith
    have e : lr (n + 1) v = lr n v * (1 + db (n + 1) v / 3) := by
      rw [← eleven, mul_div_cancel₀ _ (lr_pos n v).ne']
    rw [Pq, ih, e, Real.log_mul (lr_pos n v).ne' a1.ne', show Sq (n + 1) v = Sq n v + db (n + 1) v ^ 2 from Finset.sum_range_succ _ _]
    have : √(1 + db (n + 1) v / 3) = Real.exp (Real.log (1 + db (n + 1) v / 3) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos a1]; congr 1; ring
    rw [this, ← Real.exp_sub, ← Real.exp_add]; congr 1; ring

/-- Almost surely the supermartingale grows slower than any exponential. -/
lemma Pq_small {ε : ℝ} (he : 0 < ε) : ∀ᵐ v ∂nm, ∀ᶠ n : ℕ in atTop, Sq n v / 72 - Real.log (lr n v) / 2 ≤ ε * n := by
  have m (n : ℕ) : Measurable fun v => ENNReal.ofReal (Real.exp (-(ε * n)) * Pq n v) :=
    (((Pq_dep n).measurable.mono (Fil.le n) le_rfl).const_mul _).ennreal_ofReal
  have h1 : ∫⁻ v, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(ε * n)) * Pq n v) ∂nm ≠ ⊤ := by
    rw [lintegral_tsum fun n => (m n).aemeasurable]
    have hs : Summable fun n : ℕ => Real.exp (-(ε * n)) := by
      refine (summable_geometric_of_lt_one (Real.exp_pos (-ε)).le (Real.exp_lt_one_iff.2 (by linarith))).congr fun n => ?_
      rw [← Real.exp_nat_mul]; congr 1; ring
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum fun n => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal ((Pq_dep n).integrable.const_mul _)
      (ae_of_all _ fun v => mul_nonneg (Real.exp_pos _).le (Pq_nonneg n v)), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.exp_pos _).le (Pq_mean n))
  filter_upwards [ae_lt_top (Measurable.tsum m) h1] with v hv
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hv.ne
  filter_upwards [h2.eventually_lt_const (show (0 : ENNReal) < 1 from zero_lt_one)] with n hn
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, Pq_eq, ← Real.exp_add, Real.exp_lt_one_iff] at hn
  linarith

lemma log_lr (n : ℕ) (v : R) : Real.log (lr n v) = Real.log (LL (n + 1) v) - Real.log 2 - n * Real.log (3 / 2) := by
  rw [lr_eq, Real.log_div (LL_real_pos _ _).ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  ring

/-- **Theorem 6(c).** U_∞ = 0 if and only if the averages of the squared biases tend to zero on almost every
ray. -/
theorem six_c : Ui = 0 ↔ ∀ᵐ v ∂nm, Tendsto (fun n : ℕ => (∑ r ∈ Finset.range n, db r v ^ 2) / n) atTop (𝓝 0) := by
  refine ⟨fun h => ?_, six_c_easy⟩
  obtain ⟨l, hl⟩ := lyap
  have l1 := lyap_le h hl
  have hp : ∀ᵐ v ∂nm, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, Sq n v / 72 - Real.log (lr n v) / 2 ≤ 1 / ((k : ℝ) + 1) * n :=
    ae_all_iff.2 fun k => Pq_small (by positivity)
  filter_upwards [hl, hp] with v h1 h2
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_order.2
    ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (Av_nonneg (n + 1) v), fun a ha => ?_⟩)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < a / 1000 by positivity)
  have h3 := (tendsto_add_atTop_iff_nat 1).2 h1
  have h4 := h3.eventually_lt_const (show l < Real.log (3 / 2) + a / 1000 by linarith)
  filter_upwards [h4, h2 k, eventually_ge_atTop (Nat.ceil (2 / a))] with n g1 g2 g3
  have p : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have g3' : 2 / a ≤ n := Nat.ceil_le.1 g3
  rw [div_le_iff₀ ha] at g3'
  push_cast at g1 ⊢
  rw [div_lt_iff₀ p] at g1 ⊢
  rw [Finset.sum_range_succ', ← Sq]
  rw [log_lr] at g2
  have q1 : 1 / ((k : ℝ) + 1) * n ≤ a / 1000 * n := by gcongr
  have q2 := db_sq_le 0 v
  have q3 : Real.log (3 / 2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
  nlinarith

end Kol.Tow
