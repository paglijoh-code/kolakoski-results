/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import Mathlib

/-!
# Hellinger–Markov §3: the example `c_i = c/√((i+2) log(i+2))`

The deterministic statements behind the note's remark.
* `not_summable_log_sq`: `Σ c_i² = ∞` for `c ≠ 0`.
* `tail_log_le`: every partial sum of `Σ_{i≥s} (c_i − c_{i+1})²` is at most
  `2c² / ((s+1)² log(s+2))`, so `D_s = O(1/(s² log s))` in the deterministic half.
* `summable_weighted_tail`: `Σ_s ((s+2)/log(s+2)) · 1/((s+1)² log(s+2)) < ∞`, which is
  `Σ (s/log s) D_s < ∞`.
Both summability statements use Cauchy condensation (`summable_condensed_iff_of_eventually_nonneg`).
-/

namespace Kol.HM

open Finset Filter Real

/-- `1/(n log n)`. -/
noncomputable def fl1 (n : ℕ) : ℝ := 1 / (n * Real.log n)
/-- `1/(n log² n)`. -/
noncomputable def fl2 (n : ℕ) : ℝ := 1 / (n * Real.log n ^ 2)

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma xlogx_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) : x * Real.log x ≤ y * Real.log y := by
  have h1 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h2 : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  nlinarith

lemma fl1_nonneg (n : ℕ) : 0 ≤ fl1 n := by
  unfold fl1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    positivity

lemma fl2_nonneg (n : ℕ) : 0 ≤ fl2 n := by unfold fl2; positivity

lemma fl1_anti (k : ℕ) (hk : 2 ≤ k) : fl1 (k + 1) ≤ fl1 k := by
  unfold fl1
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) * Real.log k :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  apply one_div_le_one_div_of_le hpos
  push_cast
  exact xlogx_mono (by linarith) (by linarith)

lemma fl2_anti (k : ℕ) (hk : 2 ≤ k) : fl2 (k + 1) ≤ fl2 k := by
  unfold fl2
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < Real.log k := Real.log_pos (by linarith)
  have hl2 : Real.log k ≤ Real.log (k + 1) := Real.log_le_log (by linarith) (by linarith)
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  have : Real.log k ^ 2 ≤ Real.log (k + 1) ^ 2 := pow_le_pow_left₀ hl.le hl2 2
  nlinarith [sq_nonneg (Real.log k)]

lemma condensed_fl1 (k : ℕ) : (2 : ℝ) ^ k * fl1 (2 ^ k) = (Real.log 2)⁻¹ * (k : ℝ)⁻¹ := by
  unfold fl1
  push_cast
  rw [Real.log_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (0 : ℝ) < 2 ^ k := by positivity
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have := log_two_pos'
    field_simp

lemma condensed_fl2 (k : ℕ) :
    (2 : ℝ) ^ k * fl2 (2 ^ k) = (Real.log 2 ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
  unfold fl2
  push_cast
  rw [Real.log_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (0 : ℝ) < 2 ^ k := by positivity
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have := log_two_pos'
    field_simp

lemma not_summable_fl1 : ¬ Summable fl1 := by
  rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall fl1_nonneg)
    (eventually_atTop.mpr ⟨2, fl1_anti⟩)]
  simp only [condensed_fl1]
  intro h
  have := h.mul_left (Real.log 2)
  simp only [← mul_assoc, mul_inv_cancel₀ log_two_pos'.ne', one_mul] at this
  exact Real.not_summable_natCast_inv this

lemma summable_fl2 : Summable fl2 := by
  rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall fl2_nonneg)
    (eventually_atTop.mpr ⟨2, fl2_anti⟩)]
  simp only [condensed_fl2]
  exact (Real.summable_nat_pow_inv.mpr (by norm_num)).mul_left _

/-- **`Σ c_i² = ∞`** for `c_i = c/√((i+2) log(i+2))`, `c ≠ 0`. -/
theorem not_summable_log_sq {c : ℝ} (hc : c ≠ 0) :
    ¬ Summable fun i : ℕ => (c / √((i + 2) * Real.log (i + 2))) ^ 2 := by
  intro h
  have e : (fun i : ℕ => (c / √((i + 2) * Real.log (i + 2))) ^ 2) =
      fun i : ℕ => c ^ 2 * fl1 (i + 2) := by
    funext i
    have : (0 : ℝ) ≤ ((i : ℝ) + 2) * Real.log (i + 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]))
    rw [div_pow, Real.sq_sqrt this, fl1]; push_cast; ring
  rw [e] at h
  have h2 := h.mul_left (c ^ 2)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_mul] at h2
  exact not_summable_fl1 ((summable_nat_add_iff 2).mp h2)

/-- One step of the tail: for `n ≥ 2`,
`(1/√(n log n) − 1/√((n+1) log(n+1)))² ≤ 4/(n³ log n)`. -/
lemma step_le {n : ℝ} (hn : 2 ≤ n) :
    (1 / √(n * Real.log n) - 1 / √((n + 1) * Real.log (n + 1))) ^ 2 ≤
      4 / (n ^ 3 * Real.log n) := by
  have hL : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hL0 : 0 < Real.log n := by linarith
  set a := n * Real.log n with ha
  set b := (n + 1) * Real.log (n + 1) with hb
  have hapos : 0 < a := by positivity
  have hab : a ≤ b := xlogx_mono (by linarith) (by linarith)
  -- b − a ≤ log n + 2
  have hlog1 : Real.log (n + 1) ≤ Real.log n + 1 / n := by
    have := Real.log_le_sub_one_of_pos (show 0 < (n + 1) / n by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at this
    have e : (n + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have hba : b - a ≤ Real.log n + 2 := by
    have h1n : 1 / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    have : n * (1 / n) = 1 := by field_simp
    have e : b - a = Real.log (n + 1) + n * (Real.log (n + 1) - Real.log n) := by rw [ha, hb]; ring
    rw [e]
    have : n * (Real.log (n + 1) - Real.log n) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show Real.log (n + 1) - Real.log n ≤ 1 / n by linarith)
        (show 0 ≤ n by linarith)
      linarith
    linarith
  set u := √a
  set w := √b
  have hu : 0 < u := Real.sqrt_pos.2 hapos
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have eu : u ^ 2 = a := Real.sq_sqrt hapos.le
  have ew : w ^ 2 = b := Real.sq_sqrt (by linarith)
  have huw : u ≤ w := Real.sqrt_le_sqrt hab
  have hdiff : (1 / u - 1 / w) ^ 2 ≤ (b - a) ^ 2 / (4 * a ^ 3) := by
    have e1 : 1 / u - 1 / w = (w - u) / (u * w) := by field_simp
    have e2 : w - u = (b - a) / (w + u) := by
      rw [← ew, ← eu]; field_simp; ring
    rw [e1, e2, div_div, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hba0 : 0 ≤ (b - a) ^ 2 := sq_nonneg _
    -- ((w+u) u w)² ≥ (2u · u · u)² = 4 u⁶ ≥ 4 a³ ... compare
    have h1 : 2 * u * u * u ≤ (w + u) * (u * w) := by nlinarith [mul_pos hu hu]
    have h2 : (4 * a ^ 3) ≤ ((w + u) * (u * w)) ^ 2 := by
      have : (2 * u * u * u) ^ 2 = 4 * a ^ 3 := by rw [← eu]; ring
      rw [← this]
      exact pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [mul_le_mul_of_nonneg_left h2 hba0]
  -- (b − a)² ≤ 16 log² n (since 2 ≤ 2.9 log n)
  have hba' : (b - a) ^ 2 ≤ 16 * Real.log n ^ 2 := by
    have h0 : 0 ≤ b - a := by linarith
    have : b - a ≤ 4 * Real.log n := by linarith
    nlinarith
  calc (1 / u - 1 / w) ^ 2 ≤ (b - a) ^ 2 / (4 * a ^ 3) := hdiff
    _ ≤ 16 * Real.log n ^ 2 / (4 * a ^ 3) := by gcongr
    _ = 4 / (n ^ 3 * Real.log n) := by rw [ha]; field_simp; ring

lemma inv_cube_le {n : ℝ} (hn : 2 ≤ n) : 1 / n ^ 3 ≤ (1 / (n - 1) ^ 2 - 1 / n ^ 2) / 2 := by
  have h1 : 0 < n - 1 := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg n, mul_pos h1 h1]

/-- The sequence `c_i = c/√((i+2) log(i+2))`. -/
noncomputable def cl (c : ℝ) (i : ℕ) : ℝ := c / √(((i : ℝ) + 2) * Real.log ((i : ℝ) + 2))

lemma cl_sub_sq_le (c : ℝ) (j : ℕ) :
    (cl c j - cl c (j + 1)) ^ 2 ≤ 4 * c ^ 2 / (((j : ℝ) + 2) ^ 3 * Real.log ((j : ℝ) + 2)) := by
  have hn : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have h := step_le hn
  have e : cl c j - cl c (j + 1) = c * (1 / √(((j : ℝ) + 2) * Real.log ((j : ℝ) + 2)) -
      1 / √((((j : ℝ) + 2) + 1) * Real.log (((j : ℝ) + 2) + 1))) := by
    unfold cl; push_cast
    rw [show (j : ℝ) + 1 + 2 = (j : ℝ) + 2 + 1 by ring]; ring
  rw [e, mul_pow]
  calc c ^ 2 * _ ≤ c ^ 2 * (4 / (((j : ℝ) + 2) ^ 3 * Real.log ((j : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg c)
    _ = _ := by ring

/-- **The tail.** For `c_i = c/√((i+2) log(i+2))`, every partial sum of `Σ_{i≥s} (c_i − c_{i+1})²`
is at most `2c²/((s+1)² log(s+2))`; so `D_s = O(1/(s² log s))` in its deterministic half. -/
theorem tail_log_le (c : ℝ) (s N : ℕ) :
    ∑ i ∈ range N, (cl c (i + s) - cl c (i + s + 1)) ^ 2 ≤
      2 * c ^ 2 / (((s : ℝ) + 1) ^ 2 * Real.log ((s : ℝ) + 2)) := by
  have hL : 0 < Real.log ((s : ℝ) + 2) :=
    Real.log_pos (by linarith [(s.cast_nonneg : (0 : ℝ) ≤ s)])
  have hterm : ∀ i : ℕ, (cl c (i + s) - cl c (i + s + 1)) ^ 2 ≤
      2 * c ^ 2 / Real.log ((s : ℝ) + 2) *
        (1 / (((i + s : ℕ) : ℝ) + 1) ^ 2 - 1 / (((i + s + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    intro i
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((i + s : ℕ) : ℝ) + 2 := ⟨_, rfl⟩
    have hn2 : 2 ≤ n := by rw [hn]; linarith [((i + s : ℕ).cast_nonneg : (0 : ℝ) ≤ _)]
    have hlog : Real.log ((s : ℝ) + 2) ≤ Real.log n :=
      Real.log_le_log (by positivity)
        (by rw [hn]; push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
    have h1 := cl_sub_sq_le c (i + s)
    rw [← hn] at h1
    have hc := inv_cube_le hn2
    have e1 : ((i + s : ℕ) : ℝ) + 1 = n - 1 := by rw [hn]; ring
    have e2 : ((i + s + 1 : ℕ) : ℝ) + 1 = n := by rw [hn]; push_cast; ring
    rw [e1, e2]
    calc _ ≤ 4 * c ^ 2 / (n ^ 3 * Real.log n) := h1
      _ ≤ 4 * c ^ 2 / (n ^ 3 * Real.log ((s : ℝ) + 2)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * c ^ 2 / Real.log ((s : ℝ) + 2) * (1 / n ^ 3) := by field_simp
      _ ≤ 4 * c ^ 2 / Real.log ((s : ℝ) + 2) * ((1 / (n - 1) ^ 2 - 1 / n ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ i ∈ range N, 2 * c ^ 2 / Real.log ((s : ℝ) + 2) *
        (1 / (((i + s : ℕ) : ℝ) + 1) ^ 2 - 1 / (((i + s + 1 : ℕ) : ℝ) + 1) ^ 2) :=
        sum_le_sum fun i _ => hterm i
    _ = 2 * c ^ 2 / Real.log ((s : ℝ) + 2) *
        (1 / (((s : ℝ) + 1)) ^ 2 - 1 / (((N + s : ℕ) : ℝ) + 1) ^ 2) := by
        rw [← mul_sum]
        congr 1
        have := sum_range_sub' (fun i => 1 / (((i + s : ℕ) : ℝ) + 1) ^ 2) N
        simp only [zero_add] at this
        rw [← this]
        refine sum_congr rfl fun i _ => ?_
        rw [show i + 1 + s = i + s + 1 by omega]
    _ ≤ 2 * c ^ 2 / Real.log ((s : ℝ) + 2) * (1 / ((s : ℝ) + 1) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ 1 / (((N + s : ℕ) : ℝ) + 1) ^ 2 := by positivity
        linarith
    _ = _ := by field_simp

/-- **`Σ (s/log s) D_s < ∞`**, in the deterministic form: the weighted tail bound
`((s+2)/log(s+2)) · 2c²/((s+1)² log(s+2))` is summable. -/
theorem summable_weighted_tail (c : ℝ) :
    Summable fun s : ℕ => ((s : ℝ) + 2) / Real.log ((s : ℝ) + 2) *
      (2 * c ^ 2 / (((s : ℝ) + 1) ^ 2 * Real.log ((s : ℝ) + 2))) := by
  have h2 : Summable fun s : ℕ => 8 * c ^ 2 * fl2 (s + 2) :=
    ((summable_nat_add_iff 2).mpr summable_fl2).mul_left _
  refine Summable.of_nonneg_of_le (fun s => ?_) (fun s => ?_) h2
  · have : 0 < Real.log ((s : ℝ) + 2) :=
      Real.log_pos (by linarith [(s.cast_nonneg : (0 : ℝ) ≤ s)])
    positivity
  · have hs : (0 : ℝ) ≤ s := s.cast_nonneg
    have hL : 0 < Real.log ((s : ℝ) + 2) := Real.log_pos (by linarith)
    unfold fl2; push_cast
    rw [div_mul_div_comm, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq : ((s : ℝ) + 2) ^ 2 ≤ 4 * ((s : ℝ) + 1) ^ 2 := by nlinarith
    have hc : 0 ≤ c ^ 2 * Real.log ((s : ℝ) + 2) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq hc]

end Kol.HM
