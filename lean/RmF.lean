import RmWin
import OpThree

/-! structure/rate-and-morphicity, (5.2): windows under (F). -/
namespace Kol.Rm
open Finset Filter Topology Kol.Lc.Cut
open Kol.Lc (Ray)
variable {k n H : ℕ}

/-- Condition (F). -/
def CondF : Prop := Tendsto (fun h : ℕ => (h:ENNReal)*Op.Tl ee h) atTop (𝓝 0)

lemma CondF.fin (hF : CondF) : ∀ᶠ h in atTop, Op.Tl ee h ≠ ⊤ := by
  filter_upwards [hF.eventually (gt_mem_nhds (show (0:ENNReal) < 1 by norm_num)),eventually_ge_atTop 1]
    with h a h1 e
  rw [e,ENNReal.mul_top (by exact_mod_cast (show h ≠ 0 by omega))] at a
  exact absurd a (by simp)

lemma part_tl {p : ℕ} (hp : Op.Tl ee p ≠ ⊤) (q : ℕ) : ∑ m ∈ Ico p q, ee m^2 ≤ (Op.Tl ee p).toReal := by
  rw [sum_Ico_eq_sum_range]
  refine (ENNReal.ofReal_le_iff_le_toReal hp).1 ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  exact sum_le_tsum _

/-- V is o(1/k), uniformly in the height. -/
theorem VV_small (hF : CondF) {ε : ℝ} (he : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ H, VV k H*k ≤ ε := by
  have a : Tendsto (fun h : ℕ => (h:ℝ)*(Op.Tl ee h).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hF
    simpa only [Function.comp_def,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_zero] using this
  have pt : Tendsto (fun k : ℕ => (k+3)/4-1) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨4*b+4,fun k hk => by omega⟩
  have b : Tendsto (fun k : ℕ => (k:ℝ)*(0.892^2)^k) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [pt.eventually hF.fin,pt.eventually (a.eventually (gt_mem_nhds (show 0 < ε/7744 by positivity))),
    b.eventually (gt_mem_nhds (show 0 < ε/250 by positivity)),eventually_ge_atTop 8] with k h1 h2 h3 h4 H
  have c := part_tl h1 (H-1)
  have k1 : (k:ℝ) ≤ 8*(((k+3)/4-1:ℕ):ℝ) := by exact_mod_cast (show k ≤ 8*((k+3)/4-1) by omega)
  have k0 := Nat.cast_nonneg (α := ℝ) k
  have t0 := ENNReal.toReal_nonneg (a := Op.Tl ee ((k+3)/4-1))
  have d := mul_le_mul_of_nonneg_right c k0
  have e := mul_le_mul_of_nonneg_left k1 t0
  unfold VV
  rw [pow_mul]
  linarith

open Classical in
/-- **(5.2)**: under (F), one constant for all 2-tiles. -/
theorem five_two (hF : CondF) {t A : ℝ} (ht : 0 < t) (hA : 0 < A) : ∃ C : ℝ, ∀ (H n : ℕ) (y : Ray),
    1 ≤ n → n ≤ (ex H y).length →
    (((range ((ex H y).length-n+1)).filter fun s =>
      t ≤ |be (((ex H y).drop s).take n)-psi H y|).card:ℝ) ≤ C*(n:ℝ)^(-A)*(ex H y).length := by
  have p2 : ∀ᶠ k : ℕ in atTop, (16/t:ℝ) ≤ 2^k :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop _
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((VV_small hF (show 0 < t^2/(24*A) by positivity)).and
    (p2.and (eventually_ge_atTop 8)))
  refine ⟨2+((2^(2*K+2):ℕ):ℝ)^A,fun H n y n1 hn => ?_⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  have r0 : (0:ℝ) < (n:ℝ)^(-A) := Real.rpow_pos_of_pos n0 _
  have T0 := Nat.cast_nonneg (α := ℝ) (ex H y).length
  set N0 : ℝ := ((2^(2*K+2):ℕ):ℝ) with hN0
  have N0p : 0 < N0^A := Real.rpow_pos_of_pos (by positivity) _
  by_cases c : n < 2^(2*K+2)
  · have a : (((range ((ex H y).length-n+1)).filter fun s =>
        t ≤ |be (((ex H y).drop s).take n)-psi H y|).card:ℝ) ≤ (ex H y).length := by
      refine Nat.cast_le.2 ((card_filter_le _ _).trans ?_)
      rw [card_range]; omega
    have b : 1 ≤ N0^A*(n:ℝ)^(-A) := by
      have := Real.rpow_le_rpow n0.le (show (n:ℝ) ≤ N0 from Nat.cast_le.2 c.le) hA.le
      rw [Real.rpow_neg n0.le,← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos n0 _)).2 this
    have := mul_le_mul_of_nonneg_right (show 1 ≤ (2+N0^A)*(n:ℝ)^(-A) by linarith) T0
    linarith
  push Not at c
  have l1 := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have l3 : 2*K+2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 c
  set k := Nat.log 2 n/2 with hk
  obtain ⟨h1,h2,h3⟩ := hK k (by omega)
  have q : 2^(2*k) ≤ n := (Nat.pow_le_pow_right (by norm_num) (by omega)).trans l1
  have kH : k ≤ H := by
    have := (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).1 (q.trans (hn.trans (ex_le H y)))
    omega
  have six := six h3 kH y n1 hn t
  have V0 := VV_pos k H
  have q' : (2:ℝ)^k*2^k ≤ n := by
    rw [← pow_add,← two_mul]; exact_mod_cast q
  have p0 : (0:ℝ) < 2^k := by positivity
  have small : (2:ℝ)^(k+3)/n ≤ t/2 := by
    rw [div_le_iff₀ n0,pow_add]
    have := (div_le_iff₀ ht).1 h2
    nlinarith [mul_le_mul_of_nonneg_left q' ht.le]
  have u1 : (t/2)^2 ≤ (max (t-2^(k+3)/n) 0)^2 :=
    pow_le_pow_left₀ (by positivity) (le_max_of_le_left (by linarith)) 2
  have lg : Real.log n ≤ 3*k := by
    have a : Real.log n ≤ Real.log ((2^(Nat.log 2 n+1):ℕ):ℝ) := Real.log_le_log n0 (Nat.cast_le.2 l2.le)
    rw [Nat.cast_pow,Real.log_pow] at a
    have b : ((Nat.log 2 n+1:ℕ):ℝ) ≤ 3*k := by exact_mod_cast (show Nat.log 2 n+1 ≤ 3*k by omega)
    have := Real.log_two_lt_d9
    rw [Nat.cast_ofNat] at a
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n+1)]
  have key : Real.exp (-(max (t-2^(k+3)/n) 0)^2/(2*VV k H)) ≤ (n:ℝ)^(-A) := by
    rw [Real.rpow_def_of_pos n0]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ (by positivity)]
    have a := (le_div_iff₀ (by positivity)).1 (h1 H)
    have b := mul_le_mul_of_nonneg_left lg (mul_pos hA V0).le
    linarith
  have a := mul_le_mul_of_nonneg_left key (show 0 ≤ 2*((ex H y).length:ℝ) by positivity)
  have b := mul_nonneg (mul_pos N0p r0).le T0
  linarith

end Kol.Rm
