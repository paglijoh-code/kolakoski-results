/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FitErrorThm1
import KolakoskiCore.FitErrorBalance
import KolakoskiCore.RangeRate

/-!
# fit-error-rate: Theorem 2 and the balance form (4)

* `thm2`: (3). For large `N` and every `b`, `W(t)/4 ≤ R_N(b)` (every difference `D p − D q`,
  `p, q ≤ t`, of `S = 2P − 3x` is at most `4 R_N(b)`), and `log₂log₂t / 24600 < R_N(b)` (by the
  range theorem's rate, `Kol.RG.K_rate`).
* `balance`: (4). With `A_N` the largest difference of 2-counts between equal-length subwords of
  `K[1..N]` and `q_N` the frequency of 2s, `t|q_N − 1/2|/2 ≤ A_N` and `W(t)/8 ≤ A_N`.
-/

namespace Kol.FER

open Kol Kol.NAT Finset Filter Real Topology

lemma tN_ge_two : ∀ᶠ N : ℕ in atTop, 2 ≤ tN N := by
  have h := tendsto_logN.eventually
    ((tendsto_rpow_atTop (show (0 : ℝ) < 0.58488 by norm_num)).eventually_ge_atTop 3)
  filter_upwards [h] with N hN
  have : logb 2 (N : ℝ) ^ (0.58488 : ℝ) < tN N + 1 := Nat.lt_floor_add_one _
  have : (2 : ℝ) < tN N := by linarith
  exact_mod_cast this.le

/-- `W(t)/2 ≤ R_N(b) + t|b − λ|`, difference by difference. -/
lemma D_diff_le {N t p q : ℕ} (f : ℝ) (htN : t ≤ N) (hp : p ≤ t) (hq : q ≤ t) :
    ((RG.D p - RG.D q : ℤ) : ℝ) / 2 ≤ RN N (fun x => f * x) + t * |f - 3 / 2| := by
  have h := abs_le_RN (fun x => f * x) (N := N) (u := q) (v := p) (by omega) (by omega)
  rw [abs_le] at h
  have hD : ((RG.D p - RG.D q : ℤ) : ℝ) = 2 * ((P p : ℝ) - P q) - 3 * ((p : ℝ) - q) := by
    rw [D_eq, D_eq]; push_cast; ring
  have hpq : |(p : ℝ) - q| ≤ t := by
    rw [abs_le]
    have : (p : ℝ) ≤ t := by exact_mod_cast hp
    have : (q : ℝ) ≤ t := by exact_mod_cast hq
    constructor <;> linarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg _,
      show (0 : ℝ) ≤ q from Nat.cast_nonneg _]
  have hb : (f - 3 / 2) * ((p : ℝ) - q) ≤ |f - 3 / 2| * t :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hpq (abs_nonneg _))
  rw [hD]
  linarith [h.2]

/-- **Theorem 2, (3).** Under the hypotheses of Theorem 1: for all large `N` and every `b`,
`W(t)/4 ≤ R_N(b)` (as: `(D p − D q)/4 ≤ R_N(b)` for all `p, q ≤ t`) and
`log₂log₂t / 24600 < R_N(b)`. -/
theorem thm2 (hcube : CubeFree) (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ b : ℝ,
      (∀ p ≤ tN N, ∀ q ≤ tN N, ((RG.D p - RG.D q : ℤ) : ℝ) / 4 ≤ RN N (fun x => b * x)) ∧
        logb 2 (logb 2 (tN N)) / 24600 < RN N (fun x => b * x) := by
  obtain ⟨N₁, h1⟩ := thm1_slope hcube hCx hCH
  obtain ⟨N₂, h2⟩ := eventually_atTop.1 tN_ge_two
  refine ⟨max (max N₁ N₂) 16, fun N hN b => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hR := h1 N hN1 b
  have ht := three_tN_le hN16
  have part : ∀ p ≤ tN N, ∀ q ≤ tN N,
      ((RG.D p - RG.D q : ℤ) : ℝ) / 4 ≤ RN N (fun x => b * x) := by
    intro p hp q hq
    have := D_diff_le (N := N) b (by omega) hp hq
    linarith
  refine ⟨part, ?_⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := RG.K_rate (tN N) (h2 N hN2)
  have := part p hp q hq
  linarith

/-! ### (4) -/

/-- `A_N`: the largest difference in counts of 2s between two equal-length subwords of
`K[1..N]` (a block `K[i+1..i+m]` has `P(i+m) − P(i) − m` twos). -/
noncomputable def AN (N : ℕ) : ℕ :=
  ((range (N + 1) ×ˢ range (N + 1) ×ˢ range (N + 1)).filter
      (fun z => z.1 + z.2.2 ≤ N ∧ z.2.1 + z.2.2 ≤ N)).sup
    (fun z => Int.natAbs (((P (z.1 + z.2.2) : ℤ) - P z.1 - z.2.2) -
      ((P (z.2.1 + z.2.2) : ℤ) - P z.2.1 - z.2.2)))

/-- `q_N`: the frequency of 2s in `K[1..N]`. -/
noncomputable def qN (N : ℕ) : ℝ := ((P N : ℝ) - N) / N

lemma T_val (i m : ℕ) : T (fun j => (val (k j) : ℝ)) i m = (P (i + m) : ℝ) - P i := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    simp only [T] at ih ⊢
    rw [Finset.sum_range_succ, ih, show i + (m + 1) = (i + m) + 1 by ring, P_succ]
    push_cast; ring

lemma block_le_AN {N i j m : ℕ} (hi : i + m ≤ N) (hj : j + m ≤ N) :
    |T (fun j => (val (k j) : ℝ)) i m - T (fun j => (val (k j) : ℝ)) j m| ≤ AN N := by
  rw [T_val, T_val]
  have hmem : (i, j, m) ∈ ((range (N + 1) ×ˢ range (N + 1) ×ˢ range (N + 1)).filter
      (fun z => z.1 + z.2.2 ≤ N ∧ z.2.1 + z.2.2 ≤ N)) := by
    simp only [mem_filter, mem_product, mem_range]; omega
  have h := Finset.le_sup (f := fun z : ℕ × ℕ × ℕ => Int.natAbs (((P (z.1 + z.2.2) : ℤ) - P z.1 -
      z.2.2) - ((P (z.2.1 + z.2.2) : ℤ) - P z.2.1 - z.2.2))) hmem
  dsimp only at h
  unfold AN
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_natAbs, Int.cast_abs] at h'
  push_cast at h'
  have e : ((P (i + m) : ℝ) - P i - m) - ((P (j + m) : ℝ) - P j - m) =
      ((P (i + m) : ℝ) - P i) - ((P (j + m) : ℝ) - P j) := by ring
  rw [e] at h'
  exact h'

/-- **(4), first step.** `R_N(b) ≤ 2A_N` for the chord slope `b = P(N)/N`. -/
theorem RN_chord_le {N : ℕ} (hN : 0 < N) :
    RN N (fun x => (P N / N : ℝ) * x) ≤ 2 * AN N := by
  set a : ℕ → ℝ := fun j => (val (k j) : ℝ)
  have key : ∀ x y, x ≤ N → y ≤ N →
      ((P y : ℝ) - P N / N * y) - ((P x : ℝ) - P N / N * x) ≤ 2 * AN N := by
    intro x y hx hy
    have hA : ∀ i j m, i + m ≤ N → j + m ≤ N → |T a i m - T a j m| ≤ (AN N : ℝ) :=
      fun i j m hi hj => block_le_AN hi hj
    have T0 : ∀ z, T a 0 z = (P z : ℝ) := fun z => by rw [T_val]; simp [P_zero]
    rcases le_total x y with hxy | hxy
    · have := range_le hN hA hxy hy
      simp only [T0] at this
      have := (abs_le.1 this).2
      linarith
    · have := range_le hN hA hxy hx
      simp only [T0] at this
      have := (abs_le.1 this).1
      linarith
  unfold RN
  rw [sub_le_iff_le_add]
  apply Finset.sup'_le
  intro y hy
  rw [← sub_le_iff_le_add']
  apply Finset.le_inf'
  intro x hx
  have := key x y (by simpa [Nat.lt_succ_iff] using hx) (by simpa [Nat.lt_succ_iff] using hy)
  dsimp only
  linarith

/-- **Balance form (4).** Under the hypotheses of Theorem 1, for all large `N`:
`t · |q_N − 1/2| / 2 ≤ A_N`, and `(D p − D q)/8 ≤ A_N` for all `p, q ≤ t` (i.e. `W(t)/8 ≤ A_N`). -/
theorem balance (hcube : CubeFree) (hCx : CHComplexity) (hCH : CHDensity) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (tN N : ℝ) * |qN N - 1 / 2| / 2 ≤ AN N ∧
      ∀ p ≤ tN N, ∀ q ≤ tN N, ((RG.D p - RG.D q : ℤ) : ℝ) / 8 ≤ AN N := by
  obtain ⟨N₁, h1⟩ := thm1_slope hcube hCx hCH
  obtain ⟨N₂, h2⟩ := thm2 hcube hCx hCH
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNp : 0 < N := le_trans (le_max_right _ _) hN
  set b : ℝ := P N / N
  have hR := RN_chord_le hNp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNp
  have hq : qN N - 1 / 2 = b - 3 / 2 := by
    simp only [qN, b]; field_simp; ring
  refine ⟨?_, fun p hp q hq' => ?_⟩
  · have := h1 N hN1 b
    rw [hq]; linarith
  · have := (h2 N hN2 b).1 p hp q hq'
    linarith

end Kol.FER
