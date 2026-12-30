import HdOdd
import CpLow

/-!
# measures/history-density, Theorem 5

o(n) = `Cp.om n` is the limit share of odd distances for the words of n letters (note two-copies).
* `mean_Dh`: E_Q D_h ≤ 2·o(m) + 2m·(2/3)^h.
* `theorem_five`: if Σ_k o(2^k) < ∞, then d > 0 almost surely.
* `theorem_five_often`: if d = 0 almost surely, then o(n) ≥ 1/(log n·(log log n)²) for infinitely many n (log to base 2).
-/

namespace Kol.Hd
open MeasureTheory ProbabilityTheory Set Filter Topology Kol.Uq
open Dk hiding pt
open FG hiding Q
open TT hiding rs
open TZ hiding lt
open DZ.Ray (R Agr Cy fm)
open scoped ENNReal

lemma Dh_nonneg (h : ℕ) (z : Z) : 0 ≤ Dh h z := by
  have := div_le_one_of_le₀ (ENNReal.toReal_mono (D_ne 1 h z) (D_anti 1 (show ((h:ℕ):ℕ∞) ≤ (h+1:ℕ) by exact_mod_cast Nat.le_succ h) z))
    ENNReal.toReal_nonneg
  unfold Dh; linarith
lemma Dh_le (h : ℕ) (z : Z) : Dh h z ≤ 1 := by
  have : 0 ≤ (D 1 (h+1:ℕ) z).toReal/(D 1 h z).toReal := by positivity
  unfold Dh; linarith
lemma int_Dh (h : ℕ) : Integrable (fun w => Dh h (pt w)) Q :=
  .of_bound ((measurable_Dh h).comp Uq.measurable_pt).aestronglyMeasurable 1 (.of_forall fun w => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Dh_nonneg h _)]; exact Dh_le h _)

theorem mean_Dh {h : ℕ} (hh : 1 ≤ h) (m : ℕ) : ∫ w, Dh h (pt w) ∂Q ≤ 2*Cp.om m+2*m*(2/3)^h := by
  have mL : MeasurableSet {x : ℤ → Bool | 2*(m:ℝ) ≤ ln h x} := measurableSet_le measurable_const (measurable_ln h)
  have iO : Integrable (Oh h) nu := .of_bound (measurable_Oh h).aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (Oh_nonneg h _)]; exact Oh_le h _)
  have iL : Integrable (fun x => 2*(m:ℝ)*(ln h x)⁻¹) nu := .of_bound
    ((measurable_ln h).inv.const_mul _).aestronglyMeasurable (2*m) (by
      filter_upwards [ae_Xs nu_mem] with x hx
      have p := tl_nonpos_th_pos h hx
      have : (1:ℝ) ≤ ln h x := by unfold ln; exact_mod_cast (by omega : 1 ≤ th h x-tl h x)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ this))
  rw [lemma_two_a hh,← integral_add_compl mL iO]
  refine add_le_add (lemma_two_b h m) ?_
  rw [← mean_inv h,← integral_const_mul,← integral_indicator mL.compl]
  refine integral_mono_ae (iO.indicator mL.compl) iL ?_
  filter_upwards [ae_Xs nu_mem] with x hx
  have p := ln_pos h hx
  by_cases q : x ∈ {x : ℤ → Bool | 2*(m:ℝ) ≤ ln h x}
  · rw [indicator_of_notMem (Set.notMem_compl_iff.2 q)]; positivity
  · rw [indicator_of_mem (show x ∈ {x : ℤ → Bool | 2*(m:ℝ) ≤ ln h x}ᶜ from q)]
    refine (Oh_le h x).trans ?_
    have q : ln h x < 2*(m:ℝ) := not_le.1 q
    rw [← div_eq_mul_inv,le_div_iff₀ p]; linarith

/-! ### Series -/

lemma sum_quarter {f : ℕ → ℝ} (f0 : ∀ n, 0 ≤ f n) (s : Summable f) : Summable fun h : ℕ => f (h/4) := by
  have e (N : ℕ) : ∑ h ∈ Finset.range (4*N), f (h/4) = 4*∑ k ∈ Finset.range N, f k := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 4*(N+1) = 4*N+1+1+1+1 by ring,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
        Finset.sum_range_succ,ih,Finset.sum_range_succ,show 4*N/4 = N by omega,show (4*N+1)/4 = N by omega,
        show (4*N+1+1)/4 = N by omega,show (4*N+1+1+1)/4 = N by omega]
      ring
  refine summable_of_sum_range_le (c := 4*∑' k, f k) (fun h => f0 _) fun N => ?_
  calc ∑ h ∈ Finset.range N, f (h/4) ≤ ∑ h ∈ Finset.range (4*N), f (h/4) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => f0 _
    _ ≤ _ := by rw [e]; exact mul_le_mul_of_nonneg_left (s.sum_le_tsum _ fun _ _ => f0 _) (by norm_num)

lemma sum_geo : Summable fun h : ℕ => 2*((2^(h/4):ℕ):ℝ)*(2/3)^h := by
  have g : Summable fun h : ℕ => 2*((5/6:ℝ))^h := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun h => by positivity) (fun h => ?_) g
  have a : ((2:ℝ))^(h/4) ≤ (5/4)^h := calc
    (2:ℝ)^(h/4) ≤ ((5/4)^4)^(h/4) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (5/4)^(4*(h/4)) := (pow_mul _ _ _).symm
    _ ≤ (5/4)^h := pow_le_pow_right₀ (by norm_num) (by omega)
  push_cast
  calc 2*(2:ℝ)^(h/4)*(2/3)^h ≤ 2*(5/4)^h*(2/3)^h := by gcongr
    _ = 2*(5/6)^h := by rw [mul_assoc,← mul_pow]; norm_num

theorem sum_means (s : Summable fun k : ℕ => Cp.om (2^k)) : Summable fun h : ℕ => ∫ w, Dh (h+1) (pt w) ∂Q := by
  have a := ((sum_quarter (f := fun k => Cp.om (2^k)) (fun k => Cp.om_nonneg _) s).mul_left 2).add sum_geo
  refine Summable.of_nonneg_of_le (fun h => integral_nonneg fun w => Dh_nonneg _ _) (fun h => ?_) ((summable_nat_add_iff 1).2 a)
  exact mean_Dh (by omega) (2^((h+1)/4))

/-- A product of factors 1 − e_n with Σ e_n < ∞ and no factor 0 stays away from 0. -/
lemma prod_pos {a e : ℕ → ℝ} (p : ∀ n, 0 < a n) (r : ∀ n, a (n+1) = a n*(1-e n)) (e0 : ∀ n, 0 ≤ e n) (s : Summable e) :
    ∃ c > 0, ∀ n, c ≤ a n := by
  have an : Antitone a := antitone_nat_of_succ_le fun n => by
    rw [r]; exact mul_le_of_le_one_right (p n).le (by linarith [e0 n])
  obtain ⟨H,hH⟩ := ((tendsto_sum_nat_add e).eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).exists
  have t (j : ℕ) : a H*(1-∑ i ∈ Finset.range j, e (i+H)) ≤ a (j+H) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,show j+1+H = j+H+1 by ring,r]
      have := mul_le_mul_of_nonneg_right (an (Nat.le_add_left H j)) (e0 (j+H))
      nlinarith
  refine ⟨a H/2,half_pos (p H),fun n => ?_⟩
  rcases le_total n H with g | g
  · exact (half_le_self (p H).le).trans (an g)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' g
    have b : ∑ i ∈ Finset.range j, e (i+H) ≤ ∑' i, e (i+H) :=
      ((summable_nat_add_iff H).2 s).sum_le_tsum _ fun _ _ => e0 _
    have := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-∑ i ∈ Finset.range j, e (i+H) by linarith) (p H).le
    linarith [t j]

/-- If the means of the D_h have a finite sum, then d > 0. -/
theorem pos_of_means (s : Summable fun h : ℕ => ∫ w, Dh (h+1) (pt w) ∂Q) : ∀ᵐ w ∂Q, 0 < d 1 (pt w) := by
  have m (h : ℕ) : Measurable fun w => ENNReal.ofReal (Dh (h+1) (pt w)) :=
    ((measurable_Dh _).comp Uq.measurable_pt).ennreal_ofReal
  have f : ∫⁻ w, ∑' h : ℕ, ENNReal.ofReal (Dh (h+1) (pt w)) ∂Q ≠ ⊤ := by
    rw [lintegral_tsum fun h => (m h).aemeasurable]
    have e (h : ℕ) : ∫⁻ w, ENNReal.ofReal (Dh (h+1) (pt w)) ∂Q = ENNReal.ofReal (∫ w, Dh (h+1) (pt w) ∂Q) :=
      (ofReal_integral_eq_lintegral_ofReal (int_Dh _) (.of_forall fun w => Dh_nonneg _ _)).symm
    simp only [e]
    exact s.tsum_ofReal_ne_top
  have q : ∀ᵐ w ∂Q, ∀ n : ℕ, 0 < D 1 n (pt w) :=
    ae_all_iff.2 fun n => ae_of_ae_map Uq.measurable_pt.aemeasurable (D_pos lw_Q 1 n)
  filter_upwards [ae_lt_top (.tsum m) f,q] with w a q
  have q' (n : ℕ) : 0 < (D 1 n (pt w)).toReal := ENNReal.toReal_pos (q n).ne' (D_ne _ _ _)
  have a := ENNReal.summable_toReal a.ne
  simp only [ENNReal.toReal_ofReal (Dh_nonneg _ _)] at a
  obtain ⟨c,c0,hc⟩ := prod_pos (a := fun n : ℕ => (D 1 (n+1:ℕ) (pt w)).toReal) (e := fun n => Dh (n+1) (pt w))
    (fun n => q' _) (fun n => by
      have := (q' (n+1)).ne'
      unfold Dh; field_simp; ring) (fun n => Dh_nonneg _ _) a
  refine (ENNReal.ofReal_pos.2 c0).trans_le (le_iInf fun n => ?_)
  rw [ENNReal.ofReal_le_iff_le_toReal (D_ne _ _ _)]
  exact (hc n).trans (ENNReal.toReal_mono (D_ne _ _ _) (D_anti 1 (by exact_mod_cast Nat.le_succ n) _))

/-- **Theorem 5.** -/
theorem theorem_five (s : Summable fun k : ℕ => Cp.om (2^k)) : ∀ᵐ w ∂Q, 0 < d 1 (pt w) := pos_of_means (sum_means s)

/-- A decreasing sequence below 1/(log n·(log log n)²) has a finite sum over the powers of 2. -/
lemma sum_powers {f : ℕ → ℝ} (f0 : ∀ n, 0 ≤ f n) (an : ∀ {m n}, m ≤ n → f n ≤ f m)
    (h : ∀ᶠ n : ℕ in atTop, f n < 1/(Real.logb 2 n*(Real.logb 2 (Real.logb 2 n))^2)) : Summable fun k : ℕ => f (2^k) := by
  refine (summable_condensed_iff_of_nonneg (fun k => f0 _) fun {m n} _ g => an (pow_le_pow_right₀ (by norm_num) g)).1 ?_
  have t : Tendsto (fun j : ℕ => 2^2^j) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := 2) (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt (r := 2) (by norm_num))
  have b : Summable fun j : ℕ => 1/(j:ℝ)^2 := Real.summable_one_div_nat_pow.2 (by norm_num)
  refine b.of_norm_bounded_eventually_nat ?_
  filter_upwards [t.eventually h,eventually_gt_atTop 0] with j hj j0
  have l (n : ℕ) : Real.logb 2 ((2:ℝ)^n) = n := by
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
  have e : Real.logb 2 ((2^2^j:ℕ):ℝ) = 2^j := by rw [Nat.cast_pow,Nat.cast_ofNat,l]; push_cast; rfl
  rw [e,l] at hj
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (f0 _))]
  have j0 : (0:ℝ) < j := by exact_mod_cast j0
  have := mul_le_mul_of_nonneg_left hj.le (show (0:ℝ) ≤ 2^j by positivity)
  refine this.trans_eq ?_
  field_simp

/-- **Theorem 5, last statement.** -/
theorem theorem_five_often (h0 : ∀ᵐ w ∂Q, d 1 (pt w) = 0) :
    ∃ᶠ n : ℕ in atTop, 1/(Real.logb 2 n*(Real.logb 2 (Real.logb 2 n))^2) ≤ Cp.om n := by
  intro c
  have := theorem_five (sum_powers Cp.om_nonneg Cp.om_anti (c.mono fun n hn => not_le.1 hn))
  have : ∀ᵐ _ ∂Q, False := by filter_upwards [this,h0] with w a b; exact a.ne' b
  exact (NeZero.ne Q) (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 this))

end Kol.Hd
