import MtTrans
import Mathlib.Analysis.Convex.Deriv

/-!
# structure/matched-counts, §1: the critical exponent t_*, and Theorem B
-/

namespace Kol.Mt
open List hiding cons
open Set MeasureTheory Filter Topology
open Kol.Dk (Sw Sw_ofFn Sw_congr Sw_mono Sw_add Sw_mul Sw_nonneg Sw_one)
variable {s t : ℝ}

/-- The right derivative F′₊ of the pressure. -/
noncomputable def Rd (t : ℝ) : ℝ := derivWithin Pr (Ioi t) t
/-- The left derivative F′₋ of the pressure. -/
noncomputable def Ld (t : ℝ) : ℝ := derivWithin Pr (Iio t) t
/-- t_* = sup {t ≥ 1 : F(t) − tF′₊(t) > ½ log 2}, a real number or ∞. -/
noncomputable def tst : EReal :=
  sSup ((fun t : ℝ => (t:EReal)) '' {t | 1 ≤ t ∧ 1/2*Real.log 2 < Pr t-t*Rd t})

lemma mem_in (h : 0 < t) : t ∈ interior (Ici (0:ℝ)) := by rw [interior_Ici]; exact h
lemma ld_rd (h : 0 < t) : Ld t ≤ Rd t := Pr_convex.leftDeriv_le_rightDeriv_of_mem_interior (mem_in h)
lemma rd_slope (h : 0 < s) (hst : s < t) : Rd s ≤ slope Pr s t :=
  Pr_convex.rightDeriv_le_slope_of_mem_interior (mem_in h) (mem_Ici.2 (h.trans hst).le) hst
lemma slope_ld (h : 0 ≤ s) (hst : s < t) : slope Pr s t ≤ Ld t :=
  Pr_convex.slope_le_leftDeriv_of_mem_interior (mem_Ici.2 h) (mem_in (h.trans_lt hst)) hst
lemma tend_ld (h : 0 < t) : Tendsto (fun q => slope Pr q t) (𝓝[<] t) (𝓝 (Ld t)) := by
  have := hasDerivWithinAt_iff_tendsto_slope.1
    (Pr_convex.hasDerivWithinAt_leftDeriv_of_mem_interior (mem_in h))
  rw [sdiff_singleton_eq_self (by simp)] at this
  exact this.congr fun q => slope_comm _ _ _
lemma slope_mul (h : s ≠ t) : slope Pr s t*(t-s) = Pr t-Pr s := by
  rw [slope_def_field]; exact div_mul_cancel₀ _ (sub_ne_zero.2 h.symm)

lemma cont_Pr (h : 0 < t) : ContinuousAt Pr t :=
  (Pr_convex.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds (mem_in h)))

/-- Below t_* there is an exponent r > t of the defining set, and its slope serves at t. -/
lemma below (h0 : 0 ≤ t) (h : (t:EReal) < tst) :
    ∃ r, t < r ∧ 1 ≤ r ∧ 1/2*Real.log 2 < Pr t-t*Rd r ∧ (r:EReal) ≤ tst := by
  obtain ⟨_,⟨r,⟨h1,h2⟩,rfl⟩,h3⟩ := lt_sSup_iff.1 h
  have h3 : t < r := EReal.coe_lt_coe_iff.1 h3
  refine ⟨r,h3,h1,?_,le_sSup ⟨r,⟨h1,h2⟩,rfl⟩⟩
  have a := (slope_ld h0 h3).trans (ld_rd (by linarith))
  have b := mul_le_mul_of_nonneg_right a (sub_nonneg.2 h3.le)
  rw [slope_mul h3.ne] at b
  linarith

lemma adm (h0 : 0 ≤ t) (h : (t:EReal) < tst) : Adm t := by
  obtain ⟨r,h1,h2,h3,-⟩ := below h0 h
  set e := (Pr t-t*Rd r-1/2*Real.log 2)/(t+1) with he
  have e0 : 0 < e := by rw [he]; exact div_pos (by linarith) (by linarith)
  refine ⟨Rd r+e,r-t,by linarith,?_,?_⟩
  · have a := (slope_ld h0 h1).trans (ld_rd (by linarith))
    have b := mul_le_mul_of_nonneg_right a (sub_nonneg.2 h1.le)
    rw [slope_mul h1.ne] at b
    rw [add_sub_cancel]
    have := mul_pos (sub_pos.2 h1) e0
    linarith
  · have : e*(t+1) = Pr t-t*Rd r-1/2*Real.log 2 := by rw [he]; field_simp
    linarith

lemma rd_le (h : 0 < t) : Rd t ≤ Real.log (5/3) := by
  have a := rd_slope h (lt_add_one t)
  have b := (Pr_inc h.le zero_le_one).2
  rw [slope_def_field,add_sub_cancel_left,div_one] at a
  linarith

lemma log_ten : 0 < Real.log (10/9) := Real.log_pos (by norm_num)

/-- **Theorem B, the bound t_* ≥ log 2/(2 log(10/9)).** -/
theorem tst_ge : ((Real.log 2/(2*Real.log (10/9)) : ℝ):EReal) ≤ tst := by
  have L := log_ten
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  induction c with
  | bot => exact bot_le
  | top => exact absurd hc (not_lt.2 le_top)
  | coe t =>
    have hc : t < Real.log 2/(2*Real.log (10/9)) := by exact_mod_cast hc
    have g : ∀ t : ℝ, 1 ≤ t → t < Real.log 2/(2*Real.log (10/9)) → (t:EReal) ≤ tst := fun t h1 h => by
      refine le_sSup ⟨t,⟨h1,?_⟩,rfl⟩
      rw [lt_div_iff₀ (by linarith)] at h
      have a := Pr_low h1
      have b := mul_le_mul_of_nonneg_left (rd_le (by linarith : 0 < t)) (by linarith : 0 ≤ t)
      have e : Real.log (10/9) = Real.log (5/3)-Real.log (3/2) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      rw [e] at h
      linarith
    rcases le_total 1 t with h | h
    · exact g t h hc
    · refine le_trans (by exact_mod_cast h) (g 1 le_rfl ?_)
      rw [lt_div_iff₀ (by linarith),show 1*(2*Real.log (10/9)) = Real.log ((10/9)^2) by
        rw [Real.log_pow]; push_cast; ring]
      exact Real.log_lt_log (by norm_num) (by norm_num)

lemma pow_logs {m n : ℕ} :
    ((10:ℕ)^m < 2^n*9^m → (m:ℝ)*Real.log (10/9) < n*Real.log 2) ∧
    (2^n*(9:ℕ)^m < 10^m → (n:ℝ)*Real.log 2 < m*Real.log (10/9)) := by
  constructor <;> intro h
  · have : ((10/9:ℝ)^m) < 2^n := by
      rw [div_pow,div_lt_iff₀ (by positivity)]; exact_mod_cast h
    have := Real.log_lt_log (by positivity) this
    rwa [Real.log_pow,Real.log_pow] at this
  · have : (2:ℝ)^n < (10/9)^m := by
      rw [div_pow,lt_div_iff₀ (by positivity)]; exact_mod_cast h
    have := Real.log_lt_log (by positivity) this
    rwa [Real.log_pow,Real.log_pow] at this

set_option exponentiation.threshold 70000 in
/-- The decimals 3.2894… -/
theorem val_tst : 3.2894 < Real.log 2/(2*Real.log (10/9)) ∧ Real.log 2/(2*Real.log (10/9)) < 3.2895 := by
  have L := log_ten
  have a := (pow_logs (m := 65788) (n := 10000)).1 (by norm_num)
  have b := (pow_logs (m := 13158) (n := 2000)).2 (by norm_num)
  rw [lt_div_iff₀ (by linarith),div_lt_iff₀ (by linarith)]
  constructor <;> norm_num at a b ⊢ <;> linarith

theorem one_lt_tst : ((1:ℝ):EReal) < tst := by
  refine lt_of_lt_of_le ?_ tst_ge
  have := val_tst.1
  exact_mod_cast (by linarith : (1:ℝ) < Real.log 2/(2*Real.log (10/9)))

/-! ### The good elements -/

/-- The matched sums of the weights h. -/
noncomputable def XX (g : List Bool → Bool) (a b : Option Bool) (s t : ℝ) (n : ℕ) : ℝ :=
  Sw n fun v => (hh (ut a v))^s*(hh (ut b (ap g v)))^t
/-- The matched sums of the lengths. -/
noncomputable def XL (g : List Bool → Bool) (a b : Option Bool) (s t : ℝ) (n : ℕ) : ℝ :=
  Sw n fun v => ((ut a v).length:ℝ)^s*((ut b (ap g v)).length:ℝ)^t

/-- The elements for which both bounds hold. -/
structure Gg (g : List Bool → Bool) : Prop where
  up : ∀ a b, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ η > 0, ∀ᶠ n : ℕ in atTop,
    XX g a b s t n ≤ Real.exp (n*(Pr s+Pr t-Real.log 2+η))
  low : ∀ a b, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s:EReal) < tst → (t:EReal) < tst → ∀ η > 0,
    ∀ᶠ n : ℕ in atTop, Real.exp (n*(Pr s+Pr t-Real.log 2-η)) ≤ XL g a b s t n

lemma one_ut (a : Option Bool) {v : List Bool} (h : 0 < v.length) : (1:ℝ) ≤ (ut a v).length := by
  have a1 := two_a' a v
  have a2 : (4/3:ℝ)^1 ≤ (4/3)^v.length := pow_le_pow_right₀ (by norm_num) h
  have : (0:ℝ) < (ut a v).length := by linarith
  exact_mod_cast this

lemma XL_le_XX (hs : 0 ≤ s) (ht : 0 ≤ t) (g : List Bool → Bool) (a b : Option Bool) (n : ℕ) :
    XL g a b s t n ≤ XX g a b s t n := Sw_mono n fun v _ =>
  mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (len_le_hh _) hs)
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (len_le_hh _) ht) (by positivity)
    (Real.rpow_nonneg (hh_pos _).le _)

lemma XX_mono {s' t' : ℝ} (h1 : s ≤ s') (h2 : t ≤ t') (g : List Bool → Bool) (a b : Option Bool) (n : ℕ) :
    XX g a b s t n ≤ XX g a b s' t' n := Sw_mono n fun v _ =>
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by linarith [hh_ge (ut a v)]) h1)
    (Real.rpow_le_rpow_of_exponent_le (by linarith [hh_ge (ut b (ap g v))]) h2)
    (Real.rpow_nonneg (hh_pos _).le _) (Real.rpow_nonneg (hh_pos _).le _)

lemma XL_mono {s' t' : ℝ} (h1 : s ≤ s') (h2 : t ≤ t') (g : List Bool → Bool) (a b : Option Bool) {n : ℕ}
    (hn : 0 < n) : XL g a b s t n ≤ XL g a b s' t' n := Sw_mono n fun v hv =>
  mul_le_mul (Real.rpow_le_rpow_of_exponent_le (one_ut a (by omega)) h1)
    (Real.rpow_le_rpow_of_exponent_le (one_ut b (by rw [length_ap]; omega)) h2)
    (by positivity) (by positivity)

lemma XX_pos (g : List Bool → Bool) (a b : Option Bool) (s t : ℝ) (n : ℕ) : 0 < XX g a b s t n :=
  Sw_pos (fun _ => mul_pos (Real.rpow_pos_of_pos (hh_pos _) _) (Real.rpow_pos_of_pos (hh_pos _) _)) n

lemma log_small : Real.log (5/3) ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/3 by norm_num); linarith

lemma Pr_near (h0 : 0 ≤ s) (h : s ≤ t) : Pr s ≤ Pr t ∧ Pr t ≤ Pr s+(t-s) := by
  have := Pr_inc h0 (sub_nonneg.2 h)
  rw [add_sub_cancel] at this
  exact ⟨this.1,this.2.trans (by nlinarith [log_small])⟩

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {S : Ω → List Bool → Bool}

theorem ae_Gg (H : Sgn 2 μ S) : ∀ᵐ ω ∂μ, Gg (S ω) := by
  have u : ∀ᵐ ω ∂μ, ∀ (a b : Option Bool) (q r : ℚ) (j : ℕ), (0:ℝ) ≤ q → (0:ℝ) ≤ r →
      ∀ᶠ n : ℕ in atTop, XX (S ω) a b q r n ≤ Real.exp (n*(Pr q+Pr r-Real.log 2+1/((j:ℝ)+1))) := by
    simp only [ae_all_iff]
    exact fun a b q r j hq hr => up_B H hq hr a b (by positivity)
  have l : ∀ᵐ ω ∂μ, ∀ (a b : Option Bool) (q r : ℚ) (j : ℕ), (0:ℝ) ≤ q → (0:ℝ) ≤ r →
      ((q:ℝ):EReal) < tst → ((r:ℝ):EReal) < tst →
      ∀ᶠ n : ℕ in atTop, Real.exp (n*(Pr q+Pr r-Real.log 2-3*(1/((j:ℝ)+1)))) ≤ XL (S ω) a b q r n := by
    simp only [ae_all_iff]
    exact fun a b q r j hq hr h1 h2 => low_B H hq hr a b (by positivity)
      (six hq (fun _ => adm hq h1) (by positivity)) (six hr (fun _ => adm hr h2) (by positivity))
  filter_upwards [u,l] with ω u l
  constructor
  · intro a b s t hs ht η hη
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < η/4 by linarith)
    obtain ⟨q,q1,q2⟩ := exists_rat_btwn (show s < s+η/4 by linarith)
    obtain ⟨r,r1,r2⟩ := exists_rat_btwn (show t < t+η/4 by linarith)
    filter_upwards [u a b q r j (by linarith) (by linarith)] with n h
    refine (XX_mono q1.le r1.le _ a b n).trans (h.trans (Real.exp_le_exp.2 ?_))
    have := (Pr_near hs q1.le).2
    have := (Pr_near ht r1.le).2
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · intro a b s t hs ht hs' ht' η hη
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (show 0 < η/8 by linarith)
    have low (s : ℝ) (hs : 0 ≤ s) : ∃ q : ℚ, (0:ℝ) ≤ q ∧ (q:ℝ) ≤ s ∧ s-η/4 ≤ q := by
      rcases hs.eq_or_lt with h | h
      · exact ⟨0,by simp,by simp [← h],by rw [← h]; push_cast; linarith⟩
      · obtain ⟨q,q1,q2⟩ := exists_rat_btwn (show max 0 (s-η/4) < s from max_lt h (by linarith))
        exact ⟨q,(le_max_left _ _).trans q1.le,q2.le,(le_max_right _ _).trans q1.le⟩
    obtain ⟨q,q0,q1,q2⟩ := low s hs
    obtain ⟨r,r0,r1,r2⟩ := low t ht
    filter_upwards [l a b q r j q0 r0 (lt_of_le_of_lt (by exact_mod_cast q1) hs')
      (lt_of_le_of_lt (by exact_mod_cast r1) ht'),eventually_gt_atTop 0] with n h hn
    refine le_trans (Real.exp_le_exp.2 ?_) (h.trans (XL_mono q1 r1 _ a b hn))
    have := (Pr_near q0 q1).2
    have := (Pr_near r0 r1).2
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
end

lemma rate_two {X : ℕ → ℝ} {L : ℝ} (lo : ∀ η > 0, ∀ᶠ n : ℕ in atTop, Real.exp (n*(L-η)) ≤ X n)
    (up : ∀ η > 0, ∀ᶠ n : ℕ in atTop, X n ≤ Real.exp (n*(L+η))) :
    Tendsto (fun n : ℕ => Real.log (X n)/n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [lo (e/2) (by linarith),up (e/2) (by linarith),eventually_gt_atTop 0] with n h1 h2 hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have p := (Real.exp_pos _).trans_le h1
  have a := (Real.le_log_iff_exp_le p).2 h1
  have b := (Real.log_le_iff_le_exp p).2 h2
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hn',div_lt_iff₀ hn']
  constructor <;> nlinarith

/-- **Theorem B**, for a good element: all exponents in [0,t_*), for h and for the lengths. -/
theorem Gg.B {g : List Bool → Bool} (G : Gg g) (a b : Option Bool) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : (s:EReal) < tst) (ht' : (t:EReal) < tst) :
    Tendsto (fun n : ℕ => Real.log (XX g a b s t n)/n) atTop (𝓝 (Pr s+Pr t-Real.log 2)) ∧
    Tendsto (fun n : ℕ => Real.log (XL g a b s t n)/n) atTop (𝓝 (Pr s+Pr t-Real.log 2)) := by
  constructor
  · refine rate_two (fun η hη => ?_) (G.up a b s t hs ht)
    filter_upwards [G.low a b s t hs ht hs' ht' η hη] with n h using h.trans (XL_le_XX hs ht g a b n)
  · refine rate_two (G.low a b s t hs ht hs' ht') fun η hη => ?_
    filter_upwards [G.up a b s t hs ht η hη] with n h using (XL_le_XX hs ht g a b n).trans h

#print axioms ae_Gg
#print axioms Gg.B
#print axioms val_tst
#print axioms one_lt_tst
end Kol.Mt
