import KolakoskiCore.RangeTransfer

/-!
# The range theorem: scales and conclusion, without the complexity bound (C)

Scales:
- `msc B 0 = 16(B+1)`, `msc B (i+1) = (2^{8·msc B i})²`;
- `s = 512B + 1` scales, `J = 8·msc B (512B)`;
- `M₀ = 4·2^{8·msc B s}`.

If the range of h on [0, N_B] were ≤ B, where N_B = 2^{2J} M₀ + msc B s, then each scale i < s
contributes Σ_{l<2J} Δ_i(σ^l M₀) ≥ J/256 (from Lemma 7). The sum telescopes over i to at most
2J·B, while s·J/256 > 2J·B, a contradiction.

So the range on [0, N_B] is > B: the theorem with a tower-type (log*) N_B. The
log log rate of the public note needs (C) via F4 and is proved in `RangeRate.lean`.
-/

namespace Kol
namespace RG

open Finset

def msc (B : ℕ) : ℕ → ℕ
  | 0 => 16 * (B + 1)
  | i + 1 => (2 ^ (8 * msc B i)) ^ 2

def JB (B : ℕ) : ℕ := 8 * msc B (512 * B)

def M0 (B : ℕ) : ℕ := 4 * 2 ^ (8 * msc B (512 * B + 1))

/-- The explicit horizon N_B. -/
def Nbd (B : ℕ) : ℕ := 2 ^ (2 * JB B) * M0 B + msc B (512 * B + 1)

lemma msc_le_succ (B i : ℕ) : msc B i ≤ msc B (i + 1) := by
  show msc B i ≤ (2 ^ (8 * msc B i)) ^ 2
  have a := Nat.lt_two_pow_self (n := 8 * msc B i)
  have b : 2 ^ (8 * msc B i) ≤ (2 ^ (8 * msc B i)) ^ 2 := Nat.le_self_pow two_ne_zero _
  omega

lemma msc_mono (B : ℕ) : Monotone (msc B) := monotone_nat_of_le_succ (msc_le_succ B)

lemma msc_ge (B i : ℕ) : 16 * (B + 1) ≤ msc B i := msc_mono B (Nat.zero_le i)

namespace Sys

variable {S : Sys}

lemma it_add (j k n : ℕ) : S.it j (S.it k n) = S.it (j + k) n :=
  (Function.iterate_add_apply S.σ j k n).symm

lemma it_le_pow (j n : ℕ) : S.it j n ≤ 2 ^ j * n := by
  have := (S.it_F3i j (Nat.zero_le n)).2
  rw [it_zero] at this; simpa using this

lemma F_mono {m R : ℕ} (h : m ≤ R) (Y : ℕ) : S.F m Y ≤ S.F R Y := by
  unfold F
  have : S.Gs m Y ≤ S.Gs R Y := sum_le_sum fun y _ => Hb_mono h y
  gcongr

lemma F_sub_le (B : ℤ) {R m Y N : ℕ} (hY : Y + R ≤ N)
    (hW : ∀ p ≤ N, ∀ q ≤ N, S.h p - S.h q ≤ B) : S.F R Y - S.F m Y ≤ B := by
  rcases Nat.eq_zero_or_pos Y with h0 | hpos
  · subst h0; simpa [F] using hW 0 (by omega) 0 (by omega)
  have hG : S.Gs R Y - S.Gs m Y ≤ Y * B := by
    unfold Gs
    rw [← sum_sub_distrib]
    calc ∑ y ∈ range Y, (S.Hb R y - S.Hb m y) ≤ ∑ y ∈ range Y, B := by
          refine sum_le_sum fun y hy => ?_
          have a := Hb_le_of_range (S := S) (b := R) (y := y) B (by simp at hy; omega) hW
          have b := h_le_Hb (S := S) m y
          linarith
      _ = Y * B := by simp
  have hYq : (0 : ℚ) < Y := by exact_mod_cast hpos
  unfold F
  rw [← sub_div, div_le_iff₀ hYq]
  have : ((S.Gs R Y - S.Gs m Y : ℤ) : ℚ) ≤ ((Y * B : ℤ) : ℚ) := by exact_mod_cast hG
  push_cast at this
  linarith

/-- The scale-i increment at the l-th iterate of M₀. -/
def Dlt (S : Sys) (B i l : ℕ) : ℚ :=
  S.F (msc B (i + 1)) (S.it l (M0 B)) - S.F (msc B i) (S.it l (M0 B))

/-- **Range theorem (abstract, §6 form).** For every B, the range of h on [0, N_B] exceeds B. -/
theorem range_gt (B : ℕ) : ∃ p ≤ Nbd B, ∃ q ≤ Nbd B, (B : ℤ) < S.h p - S.h q := by
  by_contra hcon
  push Not at hcon
  set s := 512 * B + 1
  set J := JB B
  set N := Nbd B
  have hNdef : N = 2 ^ (2 * J) * M0 B + msc B s := rfl
  have hM0def : M0 B = 4 * 2 ^ (8 * msc B s) := rfl
  have hJ : 8 ≤ J := by
    have := msc_ge B (512 * B); simp only [J, JB]; omega
  have hM0 : M0 B ≤ S.it (2 * J) (M0 B) := le_it _ _
  have hN : S.it (2 * J) (M0 B) + msc B s ≤ N := by
    have := it_le_pow (S := S) (2 * J) (M0 B); omega
  have hD0 : ∀ i l, 0 ≤ S.Dlt B i l := fun i l => by
    unfold Dlt; linarith [F_mono (S := S) (msc_le_succ B i) (S.it l (M0 B))]
  -- each scale
  have stepB : ∀ i < s, (J : ℚ) / 256 ≤ ∑ l ∈ range (2 * J), S.Dlt B i l := by
    intro i hi
    set mi := msc B i
    have hmi : 16 * (B + 1) ≤ mi := msc_ge B i
    have hIJ : 8 * mi ≤ J := by
      have := msc_mono B (show i ≤ 512 * B by omega); simp only [J, JB, mi]; omega
    have hms : mi ≤ msc B s := msc_mono B (by omega)
    have per : ∀ k < J, (mi : ℚ) / 32 ≤ ∑ j ∈ range (8 * mi), S.Dlt B i (j + k) := by
      intro k hk
      have hM : 4 * 2 ^ (8 * mi) ≤ S.it k (M0 B) := by
        have : 2 ^ (8 * mi) ≤ 2 ^ (8 * msc B s) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have := le_it (S := S) k (M0 B)
        omega
      have hW : ∀ p ≤ S.it (8 * mi - 1) (S.it k (M0 B)), ∀ q ≤ S.it (8 * mi - 1) (S.it k (M0 B)),
          S.h p - S.h q ≤ B := by
        have e : S.it (8 * mi - 1) (S.it k (M0 B)) ≤ N := by
          rw [it_add]
          have := it_le_it (S := S) (M0 B) (show 8 * mi - 1 + k ≤ 2 * J by omega)
          omega
        exact fun p hp q hq => hcon p (hp.trans e) q (hq.trans e)
      have l7 := lemma7 (S := S) B mi (msc B (i + 1)) (S.it k (M0 B)) (by omega) (by omega)
        le_rfl hM hW
      simpa only [Dlt, it_add] using l7
    have h1 : ∑ k ∈ range J, (mi : ℚ) / 32 ≤ ∑ k ∈ range J, ∑ j ∈ range (8 * mi), S.Dlt B i (j + k) :=
      sum_le_sum fun k hk => per k (mem_range.mp hk)
    rw [sum_comm] at h1
    have h3 : ∀ j ∈ range (8 * mi), ∑ k ∈ range J, S.Dlt B i (j + k) ≤ ∑ l ∈ range (2 * J), S.Dlt B i l := by
      intro j hj
      have : ∑ k ∈ range J, S.Dlt B i (j + k) = ∑ l ∈ Ico j (j + J), S.Dlt B i l := by
        rw [sum_Ico_eq_sum_range, show j + J - j = J by omega]
      rw [this]
      refine sum_le_sum_of_subset_of_nonneg (fun l hl => ?_) fun l _ _ => hD0 i l
      simp only [mem_Ico, mem_range] at hl hj ⊢; omega
    have h4 := sum_le_sum h3
    simp only [sum_const, card_range, nsmul_eq_mul] at h1 h4
    have hmq : (0 : ℚ) < mi := by exact_mod_cast (show 0 < mi by omega)
    have : (mi : ℚ) * (J / 256) ≤ mi * ∑ l ∈ range (2 * J), S.Dlt B i l := by
      push_cast at h4
      linarith
    exact le_of_mul_le_mul_left this hmq
  -- telescope
  have tele : ∑ i ∈ range s, ∑ l ∈ range (2 * J), S.Dlt B i l =
      ∑ l ∈ range (2 * J), (S.F (msc B s) (S.it l (M0 B)) - S.F (msc B 0) (S.it l (M0 B))) := by
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    exact sum_range_sub (fun i => S.F (msc B i) (S.it l (M0 B))) s
  have upper : ∑ l ∈ range (2 * J), (S.F (msc B s) (S.it l (M0 B)) - S.F (msc B 0) (S.it l (M0 B))) ≤
      ∑ l ∈ range (2 * J), (B : ℚ) := by
    refine sum_le_sum fun l hl => ?_
    have hy : S.it l (M0 B) + msc B s ≤ N := by
      have := it_le_it (S := S) (M0 B) (show l ≤ 2 * J by simp at hl; omega); omega
    exact_mod_cast F_sub_le (S := S) (B : ℤ) hy hcon
  have lower := sum_le_sum fun i hi => stepB i (mem_range.mp hi)
  rw [tele] at lower
  have := lower.trans upper
  rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul] at this
  have hJq : (8 : ℚ) ≤ J := by exact_mod_cast hJ
  simp only [s] at this
  push_cast at this
  nlinarith

/-- Corollary: h is unbounded in absolute value. -/
theorem unbounded (B : ℕ) : ∃ n, (B : ℤ) < |S.h n| := by
  obtain ⟨p, -, q, -, hpq⟩ := range_gt (S := S) (2 * B)
  by_contra hc
  push Not at hc
  have a := (abs_le.mp (hc p)).2
  have b := (abs_le.mp (hc q)).1
  push_cast at hpq
  linarith

end Sys
end RG
end Kol
