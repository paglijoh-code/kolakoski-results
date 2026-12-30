/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqBandB

/-!
# The counting law for aligned towers

For `results/discrepancy/mean-square`: Theorem 4 (inequality (6)). The base-`128` choice of the
scales `u_i` and the sum over bands are in the proof of `four`.
-/

namespace Kol
namespace Mq

open Finset

variable (T : Tow)

lemma exists_root : ∃ w, Root w := by
  refine ⟨(2/3:ℝ)^((1:ℝ)/4), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- **Theorem 4.** With `u_i = 128^i u₀` and `J = 64 u_{s-1}`. The note also assumes
`K ≥ 1000 J`; this is not needed here, because the sum over `l < K+J` is compared directly with
the right side. -/
theorem four {s u₀ K M₀ : ℕ} (hs : 1 ≤ s) (hu : 700*s ≤ 4^u₀)
    (hM : 16*4^(64*(128^(s-1)*u₀)) ≤ M₀) :
    0.999*s*K/2048 ≤
      ∑ l ∈ range (K+64*(128^(s-1)*u₀)), V (T.x l) (T.F l M₀) := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw⟩ := exists_root
  set J := 64*(128^(s-1)*u₀) with hJ
  set v : ℕ → ℝ := fun l => V (T.x l) (T.F l M₀) with hv
  have v0 : ∀ l, 0 ≤ v l := fun l => V_nonneg _ _
  have hu5 : 5 ≤ u₀ := by
    by_contra h
    have : 4^u₀ ≤ 4^4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  set a : ℝ := 5455*s/2048 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  let S : ℕ → ℝ := fun k => ∑ j ∈ range J, w^(2*j)*v (k+j)
  let G := (range K).filter fun k => S k ≤ a
  let B := (range K).filter fun k => ¬S k ≤ a
  have hGB : G.card + B.card = K := by
    have := card_filter_add_card_filter_not (s := range K) (fun k => S k ≤ a)
    rwa [card_range] at this
  have hB : (B.card:ℝ)*1000 ≤ K := by
    have h1 : (B.card:ℝ)*a ≤ ∑ k ∈ range K, S k := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum fun k hk => (not_le.1 (mem_filter.1 hk).2).le).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
        sum_nonneg fun j _ => mul_nonneg (pow_pos hw.pos _).le (v0 _)
    have h2 : ∑ k ∈ range K, S k ≤ 5.46*∑ l ∈ range (K+J), v l := by
      simp only [S]
      rw [sum_comm]
      calc _ ≤ ∑ j ∈ range J, w^(2*j)*∑ l ∈ range (K+J), v l := by
            refine sum_le_sum fun j hj => ?_
            rw [← mul_sum]
            have hj := mem_range.1 hj
            refine mul_le_mul_of_nonneg_left ?_ (pow_pos hw.pos _).le
            exact sum_comp_le (F := fun k => k+j) (fun _ _ _ _ h => Nat.add_right_cancel h)
              (fun k hk => by have := mem_range.1 hk; omega) v0
        _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (hw.sum_two J) (sum_nonneg fun _ _ => v0 _)
    have h3 : (B.card:ℝ)*a ≤ 5.46*(0.999*s*K/2048) := h1.trans (h2.trans (by gcongr))
    have h4 : (s:ℝ)*(B.card*5455) ≤ s*(5.46*0.999*K) := by rw [ha] at h3; linarith
    have h5 := le_of_mul_le_mul_left h4 (by linarith)
    have : (0:ℝ) ≤ K := Nat.cast_nonneg _
    linarith
  have hG : 0.999*(K:ℝ) ≤ G.card := by
    have : (G.card:ℝ)+B.card = K := by exact_mod_cast hGB
    linarith
  let u : ℕ → ℕ := fun i => 128^i*u₀
  have hup : ∀ i, 4^(64*u i) = 2^(u (i+1)) := fun i => by
    rw [show 4 = 2^2 by norm_num, ← pow_mul]; congr 1; simp only [u]; ring
  have huJ : ∀ i < s, 64*u i ≤ J := fun i hi => by
    rw [hJ]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
      (by omega)))
  have hu0 : ∀ i, u₀ ≤ u i := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  let g : ℕ → ℕ → ℝ := fun l i => mn (T.F l M₀) fun y =>
    (bm (2^(u i)) (T.F l M₀) (T.h l) y - bm (2^(u (i+1))) (T.F l M₀) (T.h l) y)^2
  have g0 : ∀ l i, 0 ≤ g l i := fun l i =>
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hFM : ∀ l, M₀ ≤ T.F l M₀ := fun l => by
    have := (T.F_bounds l (Nat.zero_le M₀)).1; omega
  have hM0 : 0 < M₀ := lt_of_lt_of_le (by positivity) hM
  have h1 : ∀ i < s, 0.999*(K:ℝ)/2048 ≤ ∑ l ∈ range (K+J), g l i := fun i hi => by
    have hI := huJ i hi
    have hb : ∀ k ∈ G, ((64*u i:ℕ):ℝ)/2048 ≤ ∑ j ∈ range (64*u i), g (k+j) i := fun k hk => by
      have hS : S k ≤ a := (mem_filter.1 hk).2
      have := band (T.up k) hw (u := u i) (M := T.F k M₀) (a := a) (hu5.trans (hu0 i))
        ((Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by norm_num) hI)).trans
          (hM.trans (hFM k))) ?_ ?_
      · refine this.trans_eq (sum_congr rfl fun j _ => ?_)
        rw [Tow.g, hup, Tow.f, Tow.f, T.F_up]
        rfl
      · have e : (4:ℝ)^u₀ ≤ 4^(u i) := pow_le_pow_right₀ (by norm_num) (hu0 i)
        have : (700*s:ℝ) ≤ 4^u₀ := by exact_mod_cast hu
        rw [ha]; linarith
      · refine le_trans ?_ hS
        simp only [T.F_up]
        exact sum_le_sum_of_subset_of_nonneg (range_mono hI) fun j _ _ =>
          mul_nonneg (pow_pos hw.pos _).le (v0 _)
    have h2 : (G.card:ℝ)*(((64*u i:ℕ):ℝ)/2048) ≤
        ((64*u i:ℕ):ℝ)*∑ l ∈ range (K+J), g l i := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum hb).trans ?_
      rw [sum_comm]
      refine (sum_le_sum (g := fun _ => ∑ l ∈ range (K+J), g l i) fun j hj => ?_).trans ?_
      · have hj := mem_range.1 hj
        exact sum_comp_le (F := fun k => k+j) (φ := fun l => g l i)
          (fun _ _ _ _ h => Nat.add_right_cancel h)
          (fun k hk => by have := mem_range.1 (mem_filter.1 hk).1; omega) fun l => g0 l i
      · rw [sum_const, card_range, nsmul_eq_mul]
    have hI0 : (0:ℝ) < ((64*u i:ℕ):ℝ) := by
      have := hu0 i
      exact_mod_cast (show 0 < 64*u i by omega)
    have h3 : ((64*u i:ℕ):ℝ)*(G.card/2048) ≤ ((64*u i:ℕ):ℝ)*∑ l ∈ range (K+J), g l i := by
      linarith
    have := le_of_mul_le_mul_left h3 hI0
    linarith
  have h2 : ∀ l, ∑ i ∈ range s, g l i ≤ v l := fun l => by
    have hY : (0:ℝ) < T.F l M₀ := by exact_mod_cast hM0.trans_le (hFM l)
    have := sum_bands (fun i => 2^(u i)) (fun i => pow_dvd_pow 2 (by
      simp only [u]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))))
      (T.F l M₀) (T.h l) s
    refine le_of_mul_le_mul_left ?_ hY
    rw [mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) this
    exact mul_mn' _ _
  have h3 := sum_le_sum fun i hi => h1 i (mem_range.1 hi)
  rw [sum_const, card_range, nsmul_eq_mul, sum_comm] at h3
  have h4 := h3.trans (sum_le_sum fun l (_ : l ∈ range (K+J)) => h2 l)
  linarith

/-- The form with the mean: at least `s/2053`. -/
theorem four_mean {s u₀ K M₀ : ℕ} (hs : 1 ≤ s) (hu : 700*s ≤ 4^u₀)
    (hK : 1000*(64*(128^(s-1)*u₀)) ≤ K) (hM : 16*4^(64*(128^(s-1)*u₀)) ≤ M₀) :
    (s:ℝ)/2053 ≤ mn (K+64*(128^(s-1)*u₀)) fun l => V (T.x l) (T.F l M₀) := by
  have h := four T (K := K) hs hu hM
  set J := 64*(128^(s-1)*u₀)
  have hu0 : 0 < u₀ := by
    by_contra h0
    have : u₀ = 0 := by omega
    rw [this, pow_zero] at hu; omega
  have hJ : 0 < J := by positivity
  have h1 : (1000*J:ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (0:ℝ) < J := by exact_mod_cast hJ
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rw [mn, le_div_iff₀ (by push_cast; linarith)]
  refine le_trans ?_ h
  push_cast
  have : (s:ℝ)*(K+J) ≤ s*(1.001*K) := by gcongr; linarith
  nlinarith

end Mq
end Kol
