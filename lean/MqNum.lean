/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqFour
import MqRows
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Iterated logarithms

For `results/discrepancy/mean-square`, Sections 4 and 5: the choice of the number of bands and
the average over all horizons, for every aligned tower. `average` is the common form of Theorem 1,
Corollary 6(a) and the Remark at the end of Section 7.
-/

namespace Kol
namespace Mq

open Finset Real

variable (T : Tow)

/-- **The choice (5).** The note takes `s` as large as possible; a direct choice is enough. -/
lemma pick {x : ℝ} (hx : 3000 ≤ x) : ∃ s u₀ : ℕ, 1 ≤ s ∧ 700*s ≤ 4^u₀ ∧ 5 ≤ u₀ ∧ 0.1402*x ≤ s ∧
    1001*((64*(128^(s-1)*u₀) : ℕ):ℝ) ≤ 2^x := by
  set s := ⌈0.1402*x⌉₊ with hs
  have h1 := Nat.le_ceil (0.1402*x)
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 0.1402*x by linarith)
  rw [← hs] at h1 h2
  have h3 : 1 ≤ s := by
    have : (0:ℝ) < s := by linarith
    exact_mod_cast this
  refine ⟨s, s+5, h3, ?_, by omega, h1, ?_⟩
  · have : ∀ n : ℕ, 700*n ≤ 4^(n+5) := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih => rw [show n+1+5 = (n+5)+1 by ring, pow_succ]
                     have : 4^5 ≤ 4^(n+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
                     omega
    exact this s
  have a1 : ((128:ℝ))^(s-1) ≤ 2^(0.9814*x) := by
    rw [show (128:ℝ) = 2^7 by norm_num, ← pow_mul, ← rpow_natCast]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast [Nat.cast_sub h3]; linarith
  have a2 : (64064:ℝ)*(s+5) ≤ 2^(0.0186*x) := by
    have e : (2:ℝ)^(0.0186*x) = 2^36*2^(0.0186*x-36) := by
      rw [← rpow_natCast, ← rpow_add (by norm_num)]; congr 1; push_cast; ring
    have g : 1 + 0.69*(0.0186*x-36) ≤ (2:ℝ)^(0.0186*x-36) := by
      rw [rpow_def_of_pos (by norm_num)]
      have := add_one_le_exp (log 2*(0.0186*x-36))
      have := log_two_gt_d9
      nlinarith
    rw [e]
    have : (2:ℝ)^36*(1 + 0.69*(0.0186*x-36)) ≤ 2^36*2^(0.0186*x-36) := by gcongr
    refine le_trans ?_ this
    norm_num; linarith
  push_cast
  calc 1001*(64*((128:ℝ)^(s-1)*(s+5))) = 128^(s-1)*(64064*(s+5)) := by ring
    _ ≤ 2^(0.9814*x)*2^(0.0186*x) := by gcongr
    _ = _ := by rw [← rpow_add (by norm_num)]; congr 1; ring

/-- `H_N`. -/
noncomputable def Hn (N : ℕ) : ℝ := ∑ Y ∈ Icc 1 N, 1/(Y:ℝ)

lemma Hn_le (N : ℕ) : Hn N ≤ 1 + log N := by
  have := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at this
  push_cast at this
  simpa [Hn] using this

lemma Hn_pos {N : ℕ} (h : 1 ≤ N) : 0 < Hn N :=
  sum_pos (fun Y hY => by have := (mem_Icc.1 hY).1; positivity) ⟨1, mem_Icc.2 ⟨le_rfl, h⟩⟩

lemma sum_split (M : ℕ → ℕ) (hM : Monotone M) (φ : ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ range n, ∑ y ∈ Ico (M l) (M (l+1)), φ y = ∑ y ∈ Ico (M 0) (M n), φ y := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih,
      sum_Ico_consecutive _ (hM (by omega)) (hM (by omega))]

lemma sum_inv_sq {p q : ℕ} (hp : 0 < p) (h : p ≤ q) :
    1/(p:ℝ) - 1/q ≤ ∑ Y ∈ Ico p q, 1/(Y:ℝ)^2 := by
  induction q, h using Nat.le_induction with
  | base => simp
  | succ q h ih =>
    rw [sum_Ico_succ_top h]
    have hq : (0:ℝ) < q := by exact_mod_cast hp.trans_le h
    have : 1/(q:ℝ) - 1/((q+1:ℕ):ℝ) ≤ 1/(q:ℝ)^2 := by
      push_cast
      rw [div_sub_div _ _ hq.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma F_growth (l m : ℕ) : (T.F l m:ℝ)+1 ≤ (5/3)^l*(m+1) := by
  induction l with
  | zero => simp [Tow.F]
  | succ l ih =>
    have := (sm_growth (T.noT l) (Nat.zero_le (T.F l m))).2
    rw [sm_zero, Nat.sub_zero, Nat.sub_zero] at this
    have h : (3:ℝ)*T.F (l+1) m ≤ 5*T.F l m+2 := by exact_mod_cast this
    rw [pow_succ]; linarith

lemma F_step_ge (l m : ℕ) : 4*(T.F l m:ℝ) ≤ 3*T.F (l+1) m + 2 := by
  have := (sm_growth (T.noT l) (Nat.zero_le (T.F l m))).1
  rw [sm_zero, Nat.sub_zero, Nat.sub_zero] at this
  exact_mod_cast this

lemma F_mono_l (m : ℕ) : Monotone fun l => T.F l m := monotone_nat_of_le_succ fun l =>
  (sm_strictMono (T.x l)).le_apply

set_option exponentiation.threshold 1000 in
lemma five_thirds : (5/3:ℝ) ≤ 2^(0.737:ℝ) := by
  have h : (5/3:ℝ)^1000 ≤ (2^(0.737:ℝ))^1000 := by
    rw [← rpow_natCast ((2:ℝ)^(0.737:ℝ)), ← rpow_mul (by norm_num),
      show (0.737:ℝ)*((1000:ℕ):ℝ) = ((737:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h

lemma trivial_sum {N : ℕ} (hN : 2 ≤ N) : Hn N/24 ≤ ∑ Y ∈ Icc 1 N, ((Y:ℝ)-1)/(4*Y^2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Hn]
    simp only [show Icc 1 2 = {1,2} by decide]
    norm_num
  | succ N h ih =>
    rw [Hn, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ← Hn]
    have hq : (2:ℝ) ≤ N := by exact_mod_cast h
    have : 1/((N+1:ℕ):ℝ)/24 ≤ (((N+1:ℕ):ℝ)-1)/(4*((N+1:ℕ):ℝ)^2) := by
      push_cast
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma trivial_sum' {N : ℕ} (hN : 17 ≤ N) : Hn N/10 ≤ ∑ Y ∈ Icc 1 N, ((Y:ℝ)-1)/(4*Y^2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Hn]
    simp only [show Icc 1 17 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17} by decide]
    norm_num
  | succ N h ih =>
    rw [Hn, sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ← Hn]
    have hq : (17:ℝ) ≤ N := by exact_mod_cast h
    have : 1/((N+1:ℕ):ℝ)/10 ≤ (((N+1:ℕ):ℝ)-1)/(4*((N+1:ℕ):ℝ)^2) := by
      push_cast
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `log₂ log₂`. -/
noncomputable def LL2 (t : ℝ) : ℝ := logb 2 (logb 2 t)

lemma LL2_le {t c : ℝ} (ht : 1 < t) (h : t ≤ 2^((2:ℝ)^c)) : LL2 t ≤ c := by
  have h1 : 0 < logb 2 t := logb_pos (by norm_num) ht
  rw [LL2, logb_le_iff_le_rpow (by norm_num) h1, logb_le_iff_le_rpow (by norm_num) (by linarith)]
  exact h

lemma V_low (w : ℕ → Bool) {Y : ℕ} (hY : 1 ≤ Y) : ((Y:ℝ)-1)/(4*Y^2) ≤ V w Y/Y := by
  have h := V_ge w Y
  have h0 : (0:ℝ) < Y := by exact_mod_cast hY
  rw [div_le_div_iff₀ (by positivity) h0]
  nlinarith

/-- The large case of `average`. -/
lemma average_large {N : ℕ} (hN : 2 ≤ N) (hx : 3000 < LL2 N) {G : ℕ → ℝ}
    (hG : ∀ Y, 1 ≤ Y → Y ≤ N → ∀ j : ℕ, (j:ℝ) ≤ 2.5*logb 2 N → V (T.x j) Y ≤ G Y) :
    Hn N*LL2 N/30000 ≤ ∑ Y ∈ Icc 1 N, G Y/Y := by
  set x := LL2 N with hxd
  set Λ := logb 2 N with hΛ
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hΛ0 : 0 < Λ := logb_pos (by norm_num) hN'
  have e1 : (2:ℝ)^x = Λ := rpow_logb (by norm_num) (by norm_num) hΛ0
  have e2 : (2:ℝ)^Λ = N := rpow_logb (by norm_num) (by norm_num) (by linarith)
  obtain ⟨s, u₀, hs, hu, hu5, hsx, hJ⟩ := pick hx.le
  rw [e1] at hJ
  have hbig : (1000000:ℝ) ≤ Λ := by
    rw [← e1]
    calc (1000000:ℝ) ≤ 2^(20:ℝ) := by norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  set J := 64*(128^(s-1)*u₀) with hJd
  have hJ10 : 10 ≤ J := by
    have : 1 ≤ 128^(s-1) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  set K := ⌊1.353*Λ⌋₊ with hK
  have k1 : (K:ℝ) ≤ 1.353*Λ := Nat.floor_le (by positivity)
  have k2 : 1.353*Λ < K+1 := Nat.lt_floor_add_one _
  set M₀ := 16*4^J with hM0
  have hfour := four T (K := K) hs hu (M₀ := M₀) le_rfl
  rw [← hJd] at hfour
  have hm := F_mono_l T M₀
  have hMbig : ∀ l, 40000 ≤ T.F l M₀ := fun l => by
    have h1 := hm (Nat.zero_le l)
    have h2 : 4^10 ≤ 4^J := Nat.pow_le_pow_right (by norm_num) hJ10
    have h3 : T.F 0 M₀ = M₀ := rfl
    simp only [h3] at h1
    omega
  have hend : T.F (K+J) M₀ ≤ N := by
    have h1 := F_growth T (K+J) M₀
    have h2 : ((5:ℝ)/3)^(K+J) ≤ 2^(0.737*((K+J:ℕ):ℝ)) := by
      rw [rpow_mul (by norm_num), rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) five_thirds _
    have h3 : (M₀:ℝ)+1 ≤ 2^(2*(J:ℝ)+5) := by
      have : M₀+1 ≤ 2^(2*J+5) := by
        have : 1 ≤ 4^J := Nat.one_le_pow _ _ (by norm_num)
        rw [pow_add, pow_mul, hM0]; norm_num; omega
      have h : ((M₀+1:ℕ):ℝ) ≤ ((2^(2*J+5):ℕ):ℝ) := by exact_mod_cast this
      push_cast at h
      rw [show 2*(J:ℝ)+5 = ((2*J+5:ℕ):ℝ) by push_cast; ring, rpow_natCast]
      exact h
    have h4 : (T.F (K+J) M₀:ℝ)+1 ≤ N := by
      calc _ ≤ _ := h1
        _ ≤ 2^(0.737*((K+J:ℕ):ℝ))*2^(2*(J:ℝ)+5) :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = 2^(0.737*((K+J:ℕ):ℝ)+(2*(J:ℝ)+5)) := by rw [← rpow_add (by norm_num)]
        _ ≤ 2^Λ := rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
        _ = N := e2
    have : (T.F (K+J) M₀:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hG0 : ∀ Y ∈ Icc 1 N, 0 ≤ G Y/Y := fun Y hY => by
    have hY := mem_Icc.1 hY
    exact div_nonneg ((V_nonneg _ _).trans (hG Y hY.1 hY.2 0 (by push_cast; positivity)))
      (Nat.cast_nonneg _)
  have hstep : ∀ l < K+J, 0.24999*V (T.x l) (T.F l M₀) ≤
      ∑ Y ∈ Ico (T.F l M₀) (T.F (l+1) M₀), G Y/Y := fun l hl => by
    set p := T.F l M₀ with hp
    set q := T.F (l+1) M₀ with hq
    have hpq : p ≤ q := hm (Nat.le_succ l)
    have hqN : q ≤ N := (hm (show l+1 ≤ K+J by omega)).trans hend
    have hp4 : 40000 ≤ p := hMbig l
    have hpr : (40000:ℝ) ≤ p := by exact_mod_cast hp4
    have hg := F_step_ge T l M₀
    rw [← hp, ← hq] at hg
    have hlL : (l:ℝ) ≤ 2.5*Λ := by
      have : (l:ℝ) ≤ K+J := by exact_mod_cast hl.le
      linarith
    set v := V (T.x l) p with hv
    have v0 : 0 ≤ v := V_nonneg _ _
    have h1 : ∀ Y ∈ Ico p q, p*v*(1/(Y:ℝ)^2) ≤ G Y/Y := fun Y hY => by
      have hY := mem_Ico.1 hY
      have hY0 : (0:ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
      have h2 : p*v ≤ Y*V (T.x l) Y := mul_Vr_mono _ hY.1
      have h3 := hG Y (by omega) (by omega) l hlL
      rw [mul_one_div, div_le_div_iff₀ (by positivity) hY0]
      calc p*v*Y ≤ Y*V (T.x l) Y*Y := by gcongr
        _ ≤ Y*G Y*Y := by gcongr
        _ = _ := by ring
    refine le_trans ?_ (sum_le_sum h1)
    rw [← mul_sum]
    have h2 := sum_inv_sq (by omega) hpq
    have hq0 : (0:ℝ) < q := by linarith
    have hp0 : (0:ℝ) < p := by linarith
    calc 0.24999*v ≤ (1-p/q)*v := by
          gcongr
          rw [le_sub_comm, div_le_iff₀ hq0]; linarith
      _ = p*v*(1/p-1/q) := by field_simp
      _ ≤ _ := by gcongr
  have hsum : 0.24999*(0.999*s*K/2048) ≤ ∑ Y ∈ Icc 1 N, G Y/Y := by
    calc _ ≤ 0.24999*∑ l ∈ range (K+J), V (T.x l) (T.F l M₀) := by gcongr
      _ ≤ ∑ l ∈ range (K+J), ∑ Y ∈ Ico (T.F l M₀) (T.F (l+1) M₀), G Y/Y := by
          rw [mul_sum]; exact sum_le_sum fun l hl => hstep l (mem_range.1 hl)
      _ = ∑ Y ∈ Ico (T.F 0 M₀) (T.F (K+J) M₀), G Y/Y := sum_split _ hm _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun Y hY => by
          have hY := mem_Ico.1 hY; have := hMbig 0
          exact mem_Icc.2 ⟨by omega, by omega⟩) fun Y hY _ => hG0 Y hY
  refine le_trans ?_ hsum
  have hH : Hn N ≤ 1+0.6931472*Λ := by
    refine (Hn_le N).trans ?_
    have : log N = Λ*log 2 := by rw [hΛ, logb]; field_simp
    rw [this]
    have := log_two_lt_d9
    nlinarith
  calc Hn N*x/30000 ≤ (1+0.6931472*Λ)*x/30000 := by gcongr
    _ ≤ 0.24999*(0.999*(0.1402*x)*(1.353*Λ-1)/2048) := by
        have : (1+0.6931472*Λ)/30000 ≤ 0.24999*(0.999*0.1402*(1.353*Λ-1)/2048) := by linarith
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ x by linarith)
        linarith
    _ ≤ _ := by gcongr <;> linarith

/-- **The average over all horizons**, for every aligned tower. The function `G` has to dominate
the variances of the rows `j ≤ 2.5 log₂ N`. -/
theorem average {N : ℕ} (hN : 2 ≤ N) {G : ℕ → ℝ}
    (hG : ∀ Y, 1 ≤ Y → Y ≤ N → ∀ j : ℕ, (j:ℝ) ≤ 2.5*logb 2 N → V (T.x j) Y ≤ G Y) :
    Hn N*LL2 N/30000 ≤ ∑ Y ∈ Icc 1 N, G Y/Y := by
  rcases lt_or_ge 3000 (LL2 N) with hx | hx
  · exact average_large T hN hx hG
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hΛ0 : 0 < logb 2 (N:ℝ) := logb_pos (by norm_num) hN'
  have hH := Hn_pos (show 1 ≤ N by omega)
  have h1 : ∑ Y ∈ Icc 1 N, ((Y:ℝ)-1)/(4*Y^2) ≤ ∑ Y ∈ Icc 1 N, G Y/Y := by
    refine sum_le_sum fun Y hY => (V_low (T.x 0) (mem_Icc.1 hY).1).trans ?_
    have := hG Y (mem_Icc.1 hY).1 (mem_Icc.1 hY).2 0 (by push_cast; positivity)
    gcongr
  refine le_trans ?_ h1
  rcases le_or_gt 17 N with h | h
  · refine le_trans ?_ (trivial_sum' h)
    nlinarith
  · refine le_trans ?_ (trivial_sum hN)
    have : LL2 N ≤ 2 := LL2_le hN' (by
      have : (N:ℝ) ≤ 16 := by exact_mod_cast (show N ≤ 16 by omega)
      refine this.trans ?_
      rw [show (2:ℝ)^(2:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]; norm_num)
    nlinarith

end Mq
end Kol
