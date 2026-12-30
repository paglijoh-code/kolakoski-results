import TowExt

/-! # One ray of the Kolakoski recursion: an integrable bound for the length quotients

`results/measures/one-ray`, Section 5. For a martingale f ≥ 1 of the length law the mean of the logarithm of the
largest of f_0, …, f_n is at most the mean of log f_0 + 1. -/

namespace Kol.Tow
open Kol.DZ hiding lp
open Kol.DZ.Ray Kol.OM Filter Topology MeasureTheory
open scoped ENNReal

/-- The largest of f_0, …, f_n. -/
def Mx (f : ℕ → R → ℝ) : ℕ → R → ℝ
  | 0 => f 0
  | n + 1 => fun v => max (Mx f n v) (f (n + 1) v)

lemma Mx_dep {f : ℕ → R → ℝ} (hd : ∀ n, DepN n (f n)) (n : ℕ) : DepN n (Mx f n) := by
  induction n with
  | zero => exact hd 0
  | succ n ih =>
    intro v w e
    change max _ _ = max _ _
    rw [ih v w (e.mono n.le_succ), hd _ v w e]

lemma le_Mx (f : ℕ → R → ℝ) (n : ℕ) (v : R) : f n v ≤ Mx f n v := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

lemma Mx_mono (f : ℕ → R → ℝ) (v : R) : Monotone fun n => Mx f n v :=
  monotone_nat_of_le_succ fun _ => le_max_left _ _

lemma log_max {f : ℕ → R → ℝ} (hd : ∀ n, DepN n (f n)) (h1 : ∀ n v, 1 ≤ f n v)
    (h : ∀ n v, (LL (n + 2) v : ℝ) * f (n + 1) v + LL (n + 2) (flp n v) * f (n + 1) (flp n v) =
      3 * LL (n + 1) v * f n v) (n : ℕ) :
    ∫ v, Real.log (Mx f n v) ∂nm ≤ ∫ v, (Real.log (f 0 v) + 1) ∂nm := by
  have p (n : ℕ) (v : R) : 0 < Mx f n v := by linarith [h1 n v, le_Mx f n v]
  have dL (n : ℕ) : DepN n fun v => Real.log (Mx f n v) := fun v w e => by
    beta_reduce; rw [Mx_dep hd n v w e]
  have dQ (n : ℕ) : DepN n fun v => f n v / Mx f n v := fun v w e => by
    beta_reduce; rw [Mx_dep hd n v w e, hd n v w e]
  have dN (n : ℕ) : DepN (n + 1) fun v => f (n + 1) v / Mx f n v := fun v w e => by
    beta_reduce; rw [Mx_dep hd n v w (e.mono n.le_succ), hd _ v w e]
  have key (n : ℕ) : ∫ v, (Real.log (Mx f n v) + f n v / Mx f n v) ∂nm ≤ ∫ v, (Real.log (f 0 v) + 1) ∂nm := by
    induction n with
    | zero =>
      refine le_of_eq (integral_congr_ae (ae_of_all _ fun v => ?_))
      have := p 0 v
      change Real.log (f 0 v) + f 0 v / f 0 v = _
      rw [div_self (show f 0 v ≠ 0 from this.ne')]
    | succ n ih =>
      refine le_trans ?_ ih
      have e1 : ∫ v, (Real.log (Mx f n v) + f n v / Mx f n v) ∂nm =
          ∫ v, (Real.log (Mx f n v) + f (n + 1) v / Mx f n v) ∂nm := by
        have a1 : ∫ v, (Real.log (Mx f n v) + f n v / Mx f n v) ∂nm = _ :=
          integral_add (dL n).integrable (dQ n).integrable
        have a2 : ∫ v, (Real.log (Mx f n v) + f (n + 1) v / Mx f n v) ∂nm = _ :=
          integral_add (dL n).integrable (dN n).integrable
        have a3 := step_nm (dQ n) (dN n) (fun v => by
          rw [Mx_dep hd n _ _ (flp_agr n v), ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div, h n v])
          (MeasurableSet.univ)
        rw [setIntegral_univ, setIntegral_univ] at a3
        rw [a1, a2, a3]
      rw [e1]
      refine integral_mono ((dL _).integrable.add (dQ _).integrable) ((dL n).integrable.add (dN n).integrable) fun v => ?_
      change Real.log (max (Mx f n v) (f (n + 1) v)) + f (n + 1) v / max (Mx f n v) (f (n + 1) v) ≤
        Real.log (Mx f n v) + f (n + 1) v / Mx f n v
      rcases le_total (f (n + 1) v) (Mx f n v) with g | g
      · rw [max_eq_left g]
      · have q : 0 < f (n + 1) v := (p n v).trans_le g
        rw [max_eq_right g, div_self q.ne']
        have := Real.log_le_sub_one_of_pos (div_pos q (p n v))
        rw [Real.log_div q.ne' (p n v).ne'] at this
        linarith
  refine le_trans (integral_mono (dL n).integrable ((dL n).integrable.add (dQ n).integrable) fun v => ?_) (key n)
  exact le_add_of_nonneg_right (div_nonneg (by linarith [h1 n v]) (p n v).le)

/-- The length quotients of a ray and of its next double descendant. -/
noncomputable def fq (j n : ℕ) (y : R) : ℝ := (LL (j + 1 + (n + 1)) (put j y) : ℝ) / LL (n + 1) y

lemma fq_dep (j n : ℕ) : DepN n (fq j n) := fun v w e => by
  have : LL (j + 1 + (n + 1)) (put j v) = LL (j + 1 + (n + 1)) (put j w) := by
    refine LL_succ_congr (n := j + 1 + n) fun i hi => ?_
    rcases lt_or_ge i (j + 1) with h | h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · rw [(beg_put j _).1 i h, (beg_put j _).1 i h]
      · rw [(beg_put i _).2, (beg_put i _).2]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [put_apply, put_apply]; exact e k (by omega)
  rw [fq, fq, this, LL_succ_congr e]

lemma fq_mart (j n : ℕ) (v : R) : (LL (n + 2) v : ℝ) * fq j (n + 1) v + LL (n + 2) (flp n v) * fq j (n + 1) (flp n v) =
    3 * LL (n + 1) v * fq j n v := by
  unfold fq
  rw [show n + 1 + 1 = n + 2 from rfl, mul_div_cancel₀ _ (LL_pos _ _).ne',
    mul_div_cancel₀ _ (LL_pos _ _).ne', mul_assoc, mul_div_cancel₀ _ (LL_pos _ _).ne', put_flp]
  exact_mod_cast LL_flp (j + 1 + n) (put j v)

lemma one_le_fq (j n : ℕ) (y : R) : 1 ≤ fq j n y := by
  rw [fq, le_div_iff₀ (LL_pos _ _), one_mul]
  exact_mod_cast len_put j y (n + 1)

lemma LL_two_pow (n : ℕ) (v : R) : (LL n v : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num [LL, Wt]
  | succ n ih => rw [pow_succ]; linarith [(ratio_bd n v).2]

lemma log_two_pow (n : ℕ) (v : R) : Real.log (LL n v) ≤ n := by
  have h := Real.log_le_log (LL_real_pos n v) (LL_two_pow n v)
  rw [Real.log_pow] at h
  have : (n : ℝ) * Real.log 2 ≤ n * 1 := by gcongr; linarith [Real.log_two_lt_d9]
  linarith

/-- The supremum of the logarithms of the quotients. -/
noncomputable def Hd (j : ℕ) (y : R) : ℝ≥0∞ := ⨆ n, ENNReal.ofReal (Real.log (Mx (fq j) n y))

lemma Mx_log_meas (j n : ℕ) : Measurable fun y => Real.log (Mx (fq j) n y) :=
  Real.measurable_log.comp ((Mx_dep (fq_dep j) n).measurable.mono (Fil.le n) le_rfl)

lemma measurable_Hd (j : ℕ) : Measurable (Hd j) :=
  Measurable.iSup fun n => (Mx_log_meas j n).ennreal_ofReal

lemma Mx_one (j n : ℕ) (y : R) : 1 ≤ Mx (fq j) n y := (one_le_fq j n y).trans (le_Mx _ _ _)

lemma lint_Hd (j : ℕ) : ∫⁻ y, Hd j y ∂nm ≤ ENNReal.ofReal (j + 3) := by
  unfold Hd
  rw [lintegral_iSup (fun n => (Mx_log_meas j n).ennreal_ofReal) fun m n h y =>
    ENNReal.ofReal_le_ofReal (Real.log_le_log (by linarith [Mx_one j m y]) (Mx_mono _ y h))]
  refine iSup_le fun n => ?_
  have dn : DepN n fun y => Real.log (Mx (fq j) n y) := fun v w e => by
    beta_reduce; rw [Mx_dep (fq_dep j) n v w e]
  have d0 : DepN 0 fun y => Real.log (fq j 0 y) + 1 := fun v w e => by
    beta_reduce; rw [fq_dep j 0 v w e]
  rw [← ofReal_integral_eq_lintegral_ofReal dn.integrable (ae_of_all _ fun y => Real.log_nonneg (Mx_one j n y))]
  refine ENNReal.ofReal_le_ofReal ((log_max (fq_dep j) (one_le_fq j) (fq_mart j) n).trans ?_)
  refine (integral_mono d0.integrable (integrable_const ((j : ℝ) + 3)) fun y => ?_).trans (by simp)
  have h1 := log_two_pow (j + 1 + (0 + 1)) (put j y)
  have h2 : Real.log (fq j 0 y) ≤ Real.log (LL (j + 1 + (0 + 1)) (put j y)) :=
    Real.log_le_log (by linarith [one_le_fq j 0 y]) (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast one_le_LL _ y))
  push_cast at h1
  change Real.log (fq j 0 y) + 1 ≤ _
  linarith

lemma log_fq_le (j n : ℕ) (y : R) (hy : Hd j y ≠ ⊤) : Real.log (fq j n y) ≤ (Hd j y).toReal := by
  refine (ENNReal.ofReal_le_iff_le_toReal hy).1 (le_trans ?_ (le_iSup (fun n => ENNReal.ofReal (Real.log (Mx (fq j) n y))) n))
  exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by linarith [one_le_fq j n y]) (le_Mx _ _ _))

attribute [irreducible] Hd

lemma first_meas {F : De → R → ℝ≥0∞} (hF : ∀ a, Measurable (F a)) :
    Measurable fun w : Om => F (w 0) (Fi (sh1 w)) := by
  have m : Measurable fun p : R × De => F p.2 p.1 := measurable_from_prod_countable_left hF
  exact m.comp ((measurable_Fi.comp measurable_sh1).prodMk (measurable_pi_apply 0))

lemma lint_first {F : De → R → ℝ≥0∞} (hF : ∀ a, Measurable (F a)) :
    ∫⁻ w, F (w 0) (Fi (sh1 w)) ∂om = ∫⁻ a, ∫⁻ y, F a y ∂nm ∂dl := by
  have m2 := first_meas hF
  conv_lhs => rw [← om_cn]
  rw [lintegral_map m2 measurable_cn, lintegral_prod (fun z : De × Om => F (cn z.1 z.2 0) (Fi (sh1 (cn z.1 z.2)))) (m2.comp measurable_cn).aemeasurable]
  refine lintegral_congr fun a => ?_
  rw [← Fi_law, lintegral_map (hF a) measurable_Fi]; rfl

lemma dl_lin : ∫⁻ a : De, ENNReal.ofReal ((a.1 : ℝ) + 3) ∂dl ≠ ⊤ := by
  rw [lint_dl]
  have e (j : ℕ) : pL j * (ENNReal.ofReal ((j : ℝ) + 3) + ENNReal.ofReal ((j : ℝ) + 3)) =
      ENNReal.ofReal ((1 / 3) ^ (j + 1) * (2 * ((j : ℝ) + 3))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), pL, wq, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp only [e]
  refine Summable.tsum_ofReal_ne_top ?_
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 3 : ℝ)) (by norm_num)
  have h0 := summable_geometric_of_norm_lt_one (x := (1 / 3 : ℝ)) (by norm_num)
  refine ((h1.mul_left (2 / 3)).add (h0.mul_left 2)).congr fun j => ?_
  rw [pow_one, pow_succ]; ring

/-- The integrable bound. -/
noncomputable def Go (w : Om) : ℝ := (Hd (w 0).1 (Fi (sh1 w))).toReal + ((w 0).1 + 3)

lemma lin_int : Integrable (fun w : Om => ((w 0).1 : ℝ) + 3) om := by
  have m : Measurable fun w : Om => ((w 0).1 : ℝ) + 3 :=
    (measurable_of_countable (fun a : De => (a.1 : ℝ) + 3)).comp (measurable_pi_apply 0)
  refine ⟨m.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => by positivity)]
  have := lint_first (F := fun a _ => ENNReal.ofReal ((a.1 : ℝ) + 3)) fun _ => measurable_const
  rw [this]
  simp only [lintegral_const, measure_univ, mul_one]
  exact dl_lin.lt_top

lemma Hd_fin : ∫⁻ w, Hd (w 0).1 (Fi (sh1 w)) ∂om ≠ ⊤ := by
  rw [lint_first (F := fun a y => Hd a.1 y) fun a => measurable_Hd a.1]
  exact ne_top_of_le_ne_top dl_lin (lintegral_mono fun a => lint_Hd a.1)

lemma Hd_meas : Measurable fun w : Om => Hd (w 0).1 (Fi (sh1 w)) :=
  first_meas (F := fun a => Hd a.1) fun a => measurable_Hd a.1

lemma Go_int : Integrable Go om :=
  (integrable_toReal_of_lintegral_ne_top Hd_meas.aemeasurable Hd_fin).add lin_int

end Kol.Tow
