/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib

/-!
# Fit-error rate §5: `R_N(b) ≤ 2A_N` for the chord slope

For a real sequence `a` and a cutoff `N > 0`, let `T i m = Σ_{k<m} a(i+k)` be the block sums,
`A` a bound on `|T i m − T j m|` over equal-length blocks inside `[0, N)`, and
`b = T 0 N / N` the chord slope. Then every block deviates from `m·b` by at most `2A`
(`block_dev_le`), so the residual `e(x) = T 0 x − b·x` has range at most `2A` on `[0, N]`
(`range_le`). For Kolakoski (`a = K`), equal-length blocks differ in value sum exactly by their
difference in counts of 2s, so `A` is the note's `A_N` and `R_N(b) ≤ 2A_N`.
The proof is the note's: compare with the `N` circular blocks, whose average count is `m·b`.
-/

namespace Kol.FER

open Finset

/-- Block sums `Σ_{k<m} a(i+k)`. -/
def T (a : ℕ → ℝ) (i m : ℕ) : ℝ := ∑ k ∈ range m, a (i + k)

lemma T_add (a : ℕ → ℝ) (i m r : ℕ) : T a i (m + r) = T a i m + T a (i + m) r := by
  unfold T; rw [sum_range_add]; simp only [add_assoc]

/-- The circular block of length `m` starting at `j`, in a cycle of length `N`. -/
def C (a : ℕ → ℝ) (N j m : ℕ) : ℝ := ∑ k ∈ range m, a ((j + k) % N)

/-- The `N` circular blocks of length `m` count every letter `m` times. -/
lemma sum_C (a : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (m : ℕ) :
    ∑ j ∈ range N, C a N j m = m * T a 0 N := by
  unfold C T
  rw [sum_comm]
  have key : ∀ k : ℕ, ∑ j ∈ range N, a ((j + k) % N) = ∑ j ∈ range N, a j := by
    intro k
    have : NeZero N := ⟨hN.ne'⟩
    rw [← Fin.sum_univ_eq_sum_range (fun j => a ((j + k) % N)),
      ← Fin.sum_univ_eq_sum_range a]
    exact Fintype.sum_equiv (Equiv.addRight (Fin.ofNat N k)) _ _ (fun j => by
      simp [Fin.val_add, Nat.add_mod_mod])
  simp only [key, zero_add, sum_const, card_range, nsmul_eq_mul]

/-- Each circular block differs from a fixed ordinary block of the same length by `≤ 2A`. -/
lemma dev_C {a : ℕ → ℝ} {N : ℕ} {A : ℝ}
    (hA : ∀ i j m, i + m ≤ N → j + m ≤ N → |T a i m - T a j m| ≤ A) (hA0 : 0 ≤ A)
    {x m j : ℕ} (hxm : x + m ≤ N) (hj : j < N) : |T a x m - C a N j m| ≤ 2 * A := by
  by_cases hw : j + m ≤ N
  · have e : C a N j m = T a j m := by
      unfold C T
      refine sum_congr rfl fun k hk => ?_
      rw [Nat.mod_eq_of_lt (by simp at hk; omega)]
    rw [e]; linarith [hA x j m hxm hw]
  · obtain ⟨r, hr⟩ : ∃ r, m = (N - j) + r := ⟨m - (N - j), by omega⟩
    have eC : C a N j m = T a j (N - j) + T a 0 r := by
      unfold C T; rw [hr, sum_range_add]
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        rw [Nat.mod_eq_of_lt (by simp at hk; omega)]
      · refine sum_congr rfl fun k hk => ?_
        simp at hk
        rw [show j + (N - j + k) = k + N * 1 by omega, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega), zero_add]
    have eT : T a x m = T a x (N - j) + T a (x + (N - j)) r := by rw [hr, T_add]
    have h1 := hA x j (N - j) (by omega) (by omega)
    have h2 := hA (x + (N - j)) 0 r (by omega) (by omega)
    rw [eC, eT]
    calc |T a x (N - j) + T a (x + (N - j)) r - (T a j (N - j) + T a 0 r)|
        = |(T a x (N - j) - T a j (N - j)) + (T a (x + (N - j)) r - T a 0 r)| := by ring_nf
      _ ≤ |T a x (N - j) - T a j (N - j)| + |T a (x + (N - j)) r - T a 0 r| := abs_add_le _ _
      _ ≤ 2 * A := by linarith

/-- **Every block deviates from `m·b` by at most `2A`**, `b = T 0 N / N` the chord slope. -/
theorem block_dev_le {a : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {A : ℝ}
    (hA : ∀ i j m, i + m ≤ N → j + m ≤ N → |T a i m - T a j m| ≤ A)
    {x m : ℕ} (hxm : x + m ≤ N) : |T a x m - m * (T a 0 N / N)| ≤ 2 * A := by
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0 0 0 (by omega) (by omega))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ j ∈ range N, (T a x m - C a N j m) = N * T a x m - m * T a 0 N := by
    rw [sum_sub_distrib, sum_C a hN, sum_const, card_range, nsmul_eq_mul]
  have hb : |N * T a x m - m * T a 0 N| ≤ N * (2 * A) := by
    rw [← hsum]
    calc |∑ j ∈ range N, (T a x m - C a N j m)| ≤ ∑ j ∈ range N, |T a x m - C a N j m| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range N, 2 * A :=
          sum_le_sum fun j hj => dev_C hA hA0 hxm (by simpa using hj)
      _ = N * (2 * A) := by rw [sum_const, card_range, nsmul_eq_mul]
  have e : T a x m - m * (T a 0 N / N) = (N * T a x m - m * T a 0 N) / N := by
    field_simp
  rw [e, abs_div, abs_of_pos hNr, div_le_iff₀ hNr]
  linarith

/-- **`R_N(b) ≤ 2A`**: the residual `e(z) = T 0 z − b·z`, `b = T 0 N / N`, varies by at most `2A`
over `0 ≤ x ≤ y ≤ N`. -/
theorem range_le {a : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {A : ℝ}
    (hA : ∀ i j m, i + m ≤ N → j + m ≤ N → |T a i m - T a j m| ≤ A)
    {x y : ℕ} (hxy : x ≤ y) (hy : y ≤ N) :
    |(T a 0 y - y * (T a 0 N / N)) - (T a 0 x - x * (T a 0 N / N))| ≤ 2 * A := by
  obtain ⟨m, rfl⟩ : ∃ m, y = x + m := ⟨y - x, by omega⟩
  have h := block_dev_le hN hA (x := x) (m := m) (by omega)
  have e : T a 0 (x + m) = T a 0 x + T a x m := by rw [T_add, zero_add]
  rw [e]; push_cast
  calc |T a 0 x + T a x m - (x + m) * (T a 0 N / N) - (T a 0 x - x * (T a 0 N / N))|
      = |T a x m - m * (T a 0 N / N)| := by ring_nf
    _ ≤ 2 * A := h

end Kol.FER
