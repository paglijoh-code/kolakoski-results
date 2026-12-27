import Foundations
import KolakoskiCore.EntropyBound

/-!
# entropy-bound: the sequential conditional laws in the proof of (1)

The proof of (1) takes `q_j` to be the sequential conditional laws of the law on whole observation
strings proportional to `Q(y)³`. The chain rule (`SequentialConditional.prod_seqCond`) turns the
product `∏ q_j(Y_j)` into `Q(y)³/Z`, and `moment_identity` then gives
`E ∏ q_j(Y_j)^{2/3} = Z^{1/3}`.
Each `q_j` is a sub-probability law in the next observation given the earlier ones
(`SequentialConditional.sum_seqCond_le_one`), which is the hypothesis `Σ q ≤ 1` of `holder_step`
and of the backward induction `G_le`.
-/

open Finset SequentialConditional TypeClass Filter Topology

namespace Kol.EB

/-- **Proof of (1), with the sequential conditionals.** For a law `Q ≥ 0` on observation strings
with `Z = Σ Q³ > 0`, let `q_j` be the sequential conditional laws of `Q³/Z`. Then
`Σ_y Q(y) ∏_j q_j(y)^{2/3} = Z^{1/3}`, and each `q_j` has total mass at most one in letter `j`. -/
theorem seq_moment_identity {β : Type*} [Fintype β] [DecidableEq β] {n : ℕ}
    (Q : (Fin n → β) → ℝ) (hQ : ∀ y, 0 ≤ Q y) (hZ : 0 < ∑ y, Q y ^ 3) :
    (∑ y, Q y * ∏ j ∈ range n,
        seqCond (fun z => Q z ^ 3 / ∑ w, Q w ^ 3) j y ^ (2 / 3 : ℝ) =
      (∑ y, Q y ^ 3) ^ (1 / 3 : ℝ)) ∧
    ∀ (y : Fin n → β) (j : ℕ) (hj : j < n),
      ∑ b, seqCond (fun z => Q z ^ 3 / ∑ w, Q w ^ 3) j (Function.update y ⟨j, hj⟩ b) ≤ 1 := by
  set R : (Fin n → β) → ℝ := fun z => Q z ^ 3 / ∑ w, Q w ^ 3 with hRdef
  have hR : ∀ z, 0 ≤ R z := fun z => div_nonneg (pow_nonneg (hQ z) 3) hZ.le
  have h1 : ∑ z, R z = 1 := by rw [hRdef, ← sum_div, div_self hZ.ne']
  refine ⟨?_, fun y j hj => sum_seqCond_le_one R y hj⟩
  rw [← moment_identity univ Q hQ hZ]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.finsetProd_rpow _ _ (fun j _ => seqCond_nonneg hR j y), prod_seqCond hR h1]

/-- **The empirical-histogram corollary, counting step.** At most `(n + 1)^{|A|} · 2^{u n}` label
strings have empirical entropy at most `u`, so by (2) their mass is at most
`((n + 1)^{|A|} · 2^{u n})^{2/3} (Σ Q³)^{1/3}`. -/
theorem histogram_mass_le {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (Q : (Fin n → A) → ℝ) (hQ : ∀ y, 0 ≤ Q y) (u : ℝ) :
    ∑ y ∈ univ.filter (fun z : Fin n → A => empEntropy z ≤ u), Q y ≤
      (((n : ℝ) + 1) ^ Fintype.card A * (2 : ℝ) ^ (u * n)) ^ (2 / 3 : ℝ) *
        (∑ y, Q y ^ 3) ^ (1 / 3 : ℝ) := by
  refine (mass_le univ _ (subset_univ _) Q hQ).trans ?_
  refine mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (card_lowEntropy_le u) (by norm_num)) ?_
  exact Real.rpow_nonneg (sum_nonneg fun y _ => pow_nonneg (hQ y) 3) _

/-- **The empirical-histogram corollary.** If (1) holds in the form `Σ Q³ ≤ C · 2^{−2En}`, then
the label strings whose empirical histogram has entropy at most `u` have mass at most
`C^{1/3} (n + 1)^{|A|} (2^{(2/3)(u − E)})^n`. -/
theorem histogram_bound {A : Type*} [Fintype A] [DecidableEq A] {n : ℕ}
    (Q : (Fin n → A) → ℝ) (hQ : ∀ y, 0 ≤ Q y) {C E : ℝ} (hC : 0 ≤ C)
    (h1 : ∑ y, Q y ^ 3 ≤ C * (2 : ℝ) ^ (-(2 * E * n))) (u : ℝ) :
    ∑ y ∈ univ.filter (fun z : Fin n → A => empEntropy z ≤ u), Q y ≤
      C ^ (1 / 3 : ℝ) * ((n : ℝ) + 1) ^ Fintype.card A *
        ((2 : ℝ) ^ ((2 / 3) * (u - E))) ^ n := by
  have hN : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card A :=
    one_le_pow₀ (by have := n.cast_nonneg (α := ℝ); linarith)
  refine (histogram_mass_le Q hQ u).trans ?_
  have hS : 0 ≤ ∑ y, Q y ^ 3 := sum_nonneg fun y _ => pow_nonneg (hQ y) 3
  calc (((n : ℝ) + 1) ^ Fintype.card A * (2 : ℝ) ^ (u * n)) ^ (2 / 3 : ℝ) *
        (∑ y, Q y ^ 3) ^ (1 / 3 : ℝ)
      ≤ (((n : ℝ) + 1) ^ Fintype.card A * (2 : ℝ) ^ (u * n)) ^ (2 / 3 : ℝ) *
        (C * (2 : ℝ) ^ (-(2 * E * n))) ^ (1 / 3 : ℝ) := by gcongr
    _ = (((n : ℝ) + 1) ^ Fintype.card A) ^ (2 / 3 : ℝ) * C ^ (1 / 3 : ℝ) *
        ((2 : ℝ) ^ ((2 / 3) * (u - E))) ^ n := by
        have h0 : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ Fintype.card A := by positivity
        rw [Real.mul_rpow h0 (by positivity), Real.mul_rpow hC (by positivity),
          ← Real.rpow_mul (x := 2) (by norm_num), ← Real.rpow_mul (x := 2) (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num)]
        have : (2 : ℝ) ^ (u * n * (2 / 3)) * (2 : ℝ) ^ (-(2 * E * n) * (1 / 3)) =
            (2 : ℝ) ^ (2 / 3 * (u - E) * n) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
        rw [← this]; ring
    _ ≤ ((n : ℝ) + 1) ^ Fintype.card A * C ^ (1 / 3 : ℝ) *
        ((2 : ℝ) ^ ((2 / 3) * (u - E))) ^ n := by
        gcongr
        exact Real.rpow_le_self_of_one_le hN (by norm_num)
    _ = _ := by ring

/-- **The empirical-histogram corollary, limit form.** Under (1), for `u < E` the mass of the label
strings of empirical entropy at most `u` tends to `0` exponentially fast. -/
theorem histogram_tendsto_zero {A : Type*} [Fintype A] [DecidableEq A]
    (Q : ∀ n, (Fin n → A) → ℝ) (hQ : ∀ n y, 0 ≤ Q n y) {C E u : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ n, ∑ y, Q n y ^ 3 ≤ C * (2 : ℝ) ^ (-(2 * E * n))) (hu : u < E) :
    Tendsto (fun n => ∑ y ∈ univ.filter (fun z : Fin n → A => empEntropy z ≤ u), Q n y)
      atTop (𝓝 0) := by
  set r : ℝ := (2 : ℝ) ^ ((2 / 3) * (u - E))
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  have hlim : Tendsto (fun n : ℕ => C ^ (1 / 3 : ℝ) * ((n : ℝ) + 1) ^ Fintype.card A * r ^ n)
      atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (Fintype.card A)
      (abs_lt.2 ⟨by linarith, hr1⟩)).comp (tendsto_add_atTop_nat 1)
    have h' := (h.div_const r).const_mul (C ^ (1 / 3 : ℝ))
    rw [zero_div, mul_zero] at h'
    refine h'.congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
  refine squeeze_zero (fun n => sum_nonneg fun y _ => hQ n y) (fun n => ?_) hlim
  exact histogram_bound (Q n) (hQ n) hC (h1 n) u

end Kol.EB
