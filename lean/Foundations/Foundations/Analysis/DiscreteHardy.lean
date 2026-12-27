/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A discrete Hardy inequality for decreasing sequences

For a nonincreasing real sequence `c₁ ≥ c₂ ≥ ⋯` tending to `0`,

  `∑_{i ≥ 1} c_i² ≤ 4 ∑_{i ≥ 1} i² (c_i − c_{i+1})²`.

This is the dual (difference) form of Hardy's inequality with exponent `2`: putting
`d_i = c_i − c_{i+1} ≥ 0`, it says `∑_i (∑_{j ≥ i} d_j)² ≤ 4 ∑_i i² d_i²`.

## Main results

* `DiscreteHardy.sum_range_sq_le`: the finite form, for a nonincreasing sequence with `c_{N+1} = 0`.
* `DiscreteHardy.summable_sq_and_tsum_le`: the infinite form.

## Implementation notes

Sequences are indexed from `0` and the inequality is stated for `i ↦ c (i + 1)`, so that the sums
over `Finset.range N` are the note's sums over `1 ≤ i ≤ N`.
-/

@[expose] public section

open Finset Filter Topology

namespace DiscreteHardy

/-- Abel summation with linear weights:
`∑_{i<N} (i+1)(x_{i+1} − x_{i+2}) = ∑_{i<N} x_{i+1} − N x_{N+1}`. -/
lemma sum_range_mul_sub (x : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) + 1) * (x (i + 1) - x (i + 2)) =
      ∑ i ∈ range N, x (i + 1) - N * x (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

/-- **Discrete Hardy inequality, finite form.** If `c` is nonincreasing and `c (N + 1) = 0`, then
`∑_{1 ≤ i ≤ N} c_i² ≤ 4 ∑_{1 ≤ i ≤ N} i² (c_i − c_{i+1})²`. -/
theorem sum_range_sq_le (c : ℕ → ℝ) (hc : ∀ i, c (i + 1) ≤ c i) {N : ℕ} (hN : c (N + 1) = 0) :
    ∑ i ∈ range N, c (i + 1) ^ 2 ≤
      4 * ∑ i ∈ range N, ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2 := by
  have hanti : Antitone c := antitone_nat_of_succ_le hc
  have hpos : ∀ i < N, 0 ≤ c (i + 1) := fun i hi =>
    hN ▸ hanti (Nat.succ_le_succ hi.le)
  set S := ∑ i ∈ range N, c (i + 1) ^ 2
  set R := ∑ i ∈ range N, ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2
  set X := ∑ i ∈ range N, ((i : ℝ) + 1) * (c (i + 1) - c (i + 2)) * c (i + 1)
  have hS : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  have hSX : S ≤ 2 * X := by
    have e := sum_range_mul_sub (fun i => c i ^ 2) N
    simp only [hN, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] at e
    rw [show S = _ from e.symm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h1 := hpos i (mem_range.1 hi)
    have h2 := hc (i + 1)
    have h3 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    have h4 : 0 ≤ c (i + 1) - c (i + 2) := sub_nonneg.2 h2
    have : c (i + 1) ^ 2 - c (i + 2) ^ 2 ≤ 2 * ((c (i + 1) - c (i + 2)) * c (i + 1)) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this h3]
  have hXR : X ^ 2 ≤ R * S := by
    have := sum_mul_sq_le_sq_mul_sq (range N)
      (fun i => ((i : ℝ) + 1) * (c (i + 1) - c (i + 2))) (fun i => c (i + 1))
    simpa [X, R, S, mul_pow] using this
  have hR : 0 ≤ R := sum_nonneg fun i _ => by positivity
  have hX : 0 ≤ X := by linarith
  have h1 : S * S ≤ 4 * (R * S) := by nlinarith
  rcases hS.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith

/-- **Discrete Hardy inequality.** If `c` is nonincreasing and tends to `0`, and
`∑ i² (c_i − c_{i+1})² < ∞`, then `∑_{i ≥ 1} c_i² ≤ 4 ∑_{i ≥ 1} i² (c_i − c_{i+1})²`. -/
theorem summable_sq_and_tsum_le (c : ℕ → ℝ) (hc : ∀ i, c (i + 1) ≤ c i)
    (h0 : Tendsto c atTop (𝓝 0))
    (hs : Summable fun i : ℕ => ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2) :
    Summable (fun i => c (i + 1) ^ 2) ∧
      ∑' i, c (i + 1) ^ 2 ≤ 4 * ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2 := by
  set T := ∑' i : ℕ, ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2
  have hnn : ∀ i : ℕ, 0 ≤ ((i : ℝ) + 1) ^ 2 * (c (i + 1) - c (i + 2)) ^ 2 :=
    fun i => by positivity
  have key : ∀ M, ∑ i ∈ range M, c (i + 1) ^ 2 ≤ 4 * T := by
    intro M
    have hlim : Tendsto (fun N => ∑ i ∈ range M, (c (i + 1) - c (N + 1)) ^ 2) atTop
        (𝓝 (∑ i ∈ range M, c (i + 1) ^ 2)) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have := ((tendsto_const_nhds (x := c (i + 1))).sub
        (h0.comp (tendsto_add_atTop_nat 1))).pow 2
      simpa using this
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨M, fun N hN => ?_⟩)
    have hfin := sum_range_sq_le (fun i => c i - c (N + 1)) (fun i => by linarith [hc i])
      (N := N) (sub_self _)
    simp only [sub_sub_sub_cancel_right] at hfin
    calc ∑ i ∈ range M, (c (i + 1) - c (N + 1)) ^ 2
        ≤ ∑ i ∈ range N, (c (i + 1) - c (N + 1)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (range_mono hN) fun i _ _ => sq_nonneg _
      _ ≤ _ := hfin
      _ ≤ 4 * T := by
          gcongr
          exact hs.sum_le_tsum _ fun i _ => hnn i
  have hsum : Summable (fun i => c (i + 1) ^ 2) :=
    summable_of_sum_range_le (fun i => sq_nonneg _) key
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le key⟩

end DiscreteHardy
