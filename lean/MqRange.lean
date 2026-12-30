/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import MqFour
import MqRows

/-!
# Rows of bounded range

For `results/discrepancy/mean-square`, Section 7, "Rows of bounded range": fewer than
`2^(3612 B²)` consecutive derivative rows of a smooth word have all factors balanced up to `B`.
-/

namespace Kol
namespace Mq

open Finset

/-- A row whose height has range at most `B` has variance at most `B²/4`. -/
lemma V_le_range {w : ℕ → Bool} {B Y : ℕ} (hY : 0 < Y)
    (h : ∀ m n, |RG.ht w m - RG.ht w n| ≤ B) : V w Y ≤ (B:ℝ)^2/4 := by
  obtain ⟨m, hm, hmin⟩ := exists_min_image (range Y) (hr w) ⟨0, mem_range.2 hY⟩
  have h1 := mul_Vr_le Y (hr w) (hr w m + B/2)
  have h2 : ∑ n ∈ range Y, (hr w n - (hr w m + B/2))^2 ≤ ∑ _n ∈ range Y, (B:ℝ)^2/4 := by
    refine sum_le_sum fun n hn => ?_
    have a1 := hmin n hn
    have a2 : hr w n - hr w m ≤ B := by
      have := (le_abs_self _).trans (h n m)
      rw [hr, hr]; exact_mod_cast this
    nlinarith
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  exact le_of_mul_le_mul_left (h1.trans h2) (by exact_mod_cast hY)

lemma pow_big {e : ℕ} (h : 40 ≤ e) : 64064*(25*e+6) ≤ 2^e := by
  induction e, h using Nat.le_induction with
  | base => norm_num
  | succ e h ih => rw [pow_succ]; omega

/-- The numbers in the remark. -/
lemma range_pick {B : ℕ} (hB : 1 ≤ B) : ∃ s u₀ : ℕ, 1 ≤ s ∧ 700*s ≤ 4^u₀ ∧ 51303*B^2 < 100*s ∧
    1001*(64*(128^(s-1)*u₀)) ≤ 2^(3612*B^2) := by
  set r := 51303*B^2/100 with hr
  have h1 := Nat.div_add_mod (51303*B^2) 100
  have h2 := Nat.mod_lt (51303*B^2) (show 0 < 100 by norm_num)
  rw [← hr] at h1
  have hB2 : 1 ≤ B^2 := Nat.one_le_pow _ _ hB
  obtain ⟨e, he⟩ : ∃ e, 3612*B^2 = 7*r+e := ⟨3612*B^2-7*r, by omega⟩
  have key : ∀ u, 64064*u ≤ 2^e → 1001*(64*(128^(r+1-1)*u)) ≤ 2^(3612*B^2) := fun u hu => by
    rw [he, pow_add, pow_mul, Nat.add_sub_cancel]
    calc _ = (2^7)^r*(64064*u) := by norm_num; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hu
  rcases Nat.lt_or_ge 1 B with h | h
  · have hB4 : 4 ≤ B^2 := by nlinarith
    refine ⟨r+1, r+6, by omega, ?_, by omega, key _ ?_⟩
    · have : ∀ n : ℕ, 700*(n+1) ≤ 4^(n+6) := fun n => by
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [show n+1+6 = (n+6)+1 by ring, pow_succ]
          have : 4^6 ≤ 4^(n+6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      exact this r
    · exact (Nat.mul_le_mul_left _ (by omega)).trans (pow_big (e := e) (by omega))
  · obtain rfl : B = 1 := by omega
    have e1 : r = 513 := by omega
    have e2 : e = 21 := by omega
    exact ⟨r+1, 10, by omega, by rw [e1]; norm_num, by omega, key 10 (by rw [e2]; norm_num)⟩

/-- **Rows of bounded range**, for an aligned tower. -/
theorem bounded_rows (T : Tow) {H B : ℕ} (hB : 1 ≤ B)
    (h : ∀ j < H, ∀ m n, |RG.ht (T.x j) m - RG.ht (T.x j) n| ≤ B) : H < 2^(3612*B^2) := by
  by_contra hc
  push Not at hc
  obtain ⟨s, u₀, hs, hu, hsB, hJ⟩ := range_pick hB
  have hJH := hJ.trans hc
  have h1 := four T (K := H-64*(128^(s-1)*u₀)) hs hu le_rfl
  set J := 64*(128^(s-1)*u₀) with hJd
  rw [Nat.sub_add_cancel (by omega)] at h1
  have hH0 : 0 < H := lt_of_lt_of_le (by positivity) hc
  have h2 : ∑ l ∈ range H, V (T.x l) (T.F l (16*4^J)) ≤ ∑ _l ∈ range H, (B:ℝ)^2/4 := by
    refine sum_le_sum fun l hl => V_le_range ?_ (h l (mem_range.1 hl))
    have := (T.F_bounds l (Nat.zero_le (16*4^J))).1
    have : 0 < 4^J := by positivity
    omega
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have hHr : (0:ℝ) < H := by exact_mod_cast hH0
  have hJr : 1001*(J:ℝ) ≤ H := by exact_mod_cast hJH
  have hsr : 513.03*(B:ℝ)^2 < s := by
    have : (51303:ℝ)*B^2 < 100*s := by exact_mod_cast hsB
    linarith
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast hB
  rw [Nat.cast_sub (by omega)] at h1
  have h3 := h1.trans h2
  have h4 : 0.999*(s:ℝ)*(H*(1000/1001))/2048 ≤ 0.999*s*(H-J)/2048 := by gcongr; linarith
  have h5 : (H:ℝ)*(0.999*s*(1000/1001)/2048) ≤ H*((B:ℝ)^2/4) := by linarith
  have h6 := le_of_mul_le_mul_left h5 hHr
  nlinarith

/-- The word with run lengths `w` and first letter `c`. -/
def ex (c : Bool) (w : ℕ → Bool) (m : ℕ) : Bool := c ^^ (idx w m).bodd

lemma ex_runs (c : Bool) (w : ℕ → Bool) : Runs w (ex c w) := by
  rw [runs_iff]; intro m; simp [ex, idx]

/-- Every right half of a smooth word begins an aligned tower with any given first colours. -/
def Half.tow {w : ℕ → Bool} (h : Half w) (c : ℕ → Bool) : Tow where
  x j := Nat.rec w (fun j v => ex (c (j+1)) v) j
  half := h
  runs _ := ex_runs _ _

/-- **Rows of bounded range**, for a two-sided smooth word `z 0` with the rows `z n = Δⁿ (z 0)`. -/
theorem bounded_rows_smooth {z : ℕ → ℤ → Bool} {R : ℕ → ℤ → ℤ}
    (hz : ∀ n, FC.ExpZ (z n) (z (n+1)) (R n)) {a H B : ℕ} (hB : 1 ≤ B)
    (h : ∀ n, a ≤ n → n < a+H → ∀ (q : ℤ) (L : ℕ),
      |∑ i ∈ range L, RG.sgn (z n (q+i))| ≤ B) : H < 2^(3612*B^2) := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · positivity
  let nn : ℕ → ℕ := fun j => a+H-1-j
  let o : ℕ → ℤ := fun j => Nat.rec 0 (fun j t => R (nn (j+1)) t) j
  let x : ℕ → ℕ → Bool := fun j i => z (nn j) (o j + i)
  have hx0 : Half (x 0) := ⟨fun i => z (nn 0) (0+i),
    FC.InX.translate ⟨fun m => z (nn 0+m), fun m => R (nn 0+m), rfl, fun m => hz _⟩ 0,
    fun i => rfl⟩
  have hR : ∀ j, j+1 < H → ∀ b : ℕ,
      R (nn (j+1)) (o j + b) = o (j+1) + sm (x j) b := fun j hj b => by
    have e : nn (j+1)+1 = nn j := by simp only [nn]; omega
    induction b with
    | zero => simp [sm_zero, o]
    | succ b ih =>
      have := (hz (nn (j+1))).succ (o j + b)
      rw [e, ih] at this
      rw [sm_succ]; push_cast
      rw [← add_assoc, this, add_assoc]
  have hruns : ∀ j, j+1 < H → Runs (x j) (x (j+1)) := fun j hj b i hi => by
    have e : nn (j+1)+1 = nn j := by simp only [nn]; omega
    have h1 := (hz (nn (j+1))).run (o j + b) i (by rw [e]; exact hi)
    have h2 := (hz (nn (j+1))).run (o j + (0:ℕ)) 0 (by rw [e]; exact FC.val_pos _)
    rw [hR j hj] at h1 h2
    rw [sm_zero] at h2
    simp only [Nat.cast_zero, add_zero] at h2
    simp only [x]
    push_cast
    rw [← add_assoc, h1, add_zero, h2, Int.bodd_add, Int.bodd_coe, Bool.xor_assoc]
  let T := hx0.tow fun j => x j 0
  have hT : ∀ j < H, T.x j = x j := fun j => by
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      funext m
      have h1 := ih (by omega)
      rw [runs_iff.1 (hruns j hj) m, ← h1]
      rfl
  refine bounded_rows T hB fun j hj m n => ?_
  rw [hT j hj]
  have key : ∀ m n, m ≤ n → |RG.ht (x j) m - RG.ht (x j) n| ≤ B := fun m n hmn => by
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have := h (nn j) (by simp only [nn]; omega) (by simp only [nn]; omega) (o j + m) L
    rw [abs_sub_comm, RG.ht, RG.ht, sum_range_add, add_sub_cancel_left]
    simp only [x]; push_cast; simpa only [add_assoc] using this
  rcases le_total m n with hmn | hmn
  · exact key m n hmn
  · rw [abs_sub_comm]; exact key n m hmn

end Mq
end Kol
