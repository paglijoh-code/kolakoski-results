/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlLocal

/-!
# The self-reader over `{5, 10, 15}` has no twentieth powers

A period `p` on a window of length `20 p - 4` gives a period `q ≤ p / 5` of the run lengths on a
window of length `20 q - 4`; the run lengths are `X` again.
-/

namespace Kol
namespace CT
open SR (P P_succ P_zero)

lemma X_break (k : ℕ) : X (P X (k + 1) - 1) ≠ X (P X (k + 1)) := by
  have h := P_succ X k
  have := X_le k
  have h1 := X_run (i := k) (d := X k - 1) (by omega)
  rw [show P X k + (X k - 1) = P X (k + 1) - 1 by omega] at h1
  rw [h1, ← cl_eq]; exact (cl_ne k).symm

/-- Two neighbouring letters inside one run agree. -/
lemma X_in {k t : ℕ} (h1 : P X k < t) (h2 : t < P X (k + 1)) : X (t - 1) = X t := by
  have h := P_succ X k
  have a := X_run (i := k) (d := t - 1 - P X k) (by omega)
  have b := X_run (i := k) (d := t - P X k) (by omega)
  rw [show P X k + (t - 1 - P X k) = t - 1 by omega] at a
  rw [show P X k + (t - P X k) = t by omega] at b
  rw [a, b]

/-- `X` has the period `p` on `[s, s + 20 p - 4)`. -/
def Per (p s : ℕ) : Prop := 0 < p ∧ ∀ u, u + p + 4 < 20 * p → X (s + u) = X (s + u + p)

lemma Per.down {p s : ℕ} (h : Per p s) : ∃ q s', q < p ∧ Per q s' := by
  obtain ⟨hp, h⟩ := h
  set k := par s + 1 with hk
  have g1 : s < P X k := lt_par s
  have g2 : P X k ≤ s + 15 := by
    have := par_le s; have e := P_succ X (par s); have := X_le (par s); rw [← hk] at e; omega
  have per : ∀ b, s ≤ b → b + p + 4 < s + 20 * p → X b = X (b + p) := fun b h1 h2 => by
    have := h (b - s) (by omega); rwa [show s + (b - s) = b by omega] at this
  -- a run boundary moves to a run boundary
  have brk : ∀ j, P X (k + j) + p + 4 < s + 20 * p →
      X (P X (k + j) + p - 1) ≠ X (P X (k + j) + p) := by
    intro j hj
    have m : P X k ≤ P X (k + j) := SR.P_mono X_pos (by omega)
    have := X_break (par s + j)
    rw [show par s + j + 1 = k + j by omega] at this
    rw [show P X (k + j) + p - 1 = P X (k + j) - 1 + p by omega, ← per _ (by omega) (by omega),
      ← per _ (by omega) (by omega)]
    exact this
  have p1 : p ≠ 1 := by
    rintro rfl
    have := X_break (par s)
    refine this ?_
    rw [← hk]
    have := per (P X k - 1) (by omega) (by omega)
    rwa [show P X k - 1 + 1 = P X k by omega] at this
  obtain ⟨q, hq0, hq⟩ : ∃ q, 0 < q ∧ P X k + p = P X (k + q) := by
    have b0 := brk 0 (by simp only [add_zero]; omega)
    rw [add_zero] at b0
    have a1 := par_le (P X k + p)
    have a2 := lt_par (P X k + p)
    have a3 : P X (par (P X k + p)) = P X k + p := by
      by_contra hc
      exact b0 (X_in (k := par (P X k + p)) (by omega) a2)
    have a4 : k < par (P X k + p) := (SR.P_strictMono X_pos).lt_iff_lt.1 (show P X k < P X (par (P X k + p)) by omega)
    exact ⟨par (P X k + p) - k, by omega, by rw [show k + (par (P X k + p) - k) = par (P X k + p) by omega, a3]⟩
  have low : ∀ i j, P X i + 5 * j ≤ P X (i + j) := by
    intro i j; induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, P_succ]; have := X_le (i + j); omega
  have hqp := low k q
  -- the shift of the boundaries
  have main : ∀ j, j + 4 ≤ 19 * q → ∀ i ≤ j, P X (k + i) + p = P X (k + q + i) := by
    intro j; induction j with
    | zero => intro _ i hi; obtain rfl : i = 0 := by omega
              simpa using hq
    | succ j ih =>
      intro hj i hi
      have ih := ih (by omega)
      rcases Nat.lt_or_ge i (j + 1) with g | g
      · exact ih i (by omega)
      obtain rfl : i = j + 1 := by omega
      have bound : ∀ m i, i ≤ j + 1 → i ≤ (m + 1) * q →
          P X (k + i) + 5 * ((m + 1) * q - i) ≤ P X k + (m + 1) * p := by
        intro m; induction m with
        | zero =>
          intro i _ hi
          have := low (k + i) (q - i)
          rw [show k + i + (q - i) = k + q by omega] at this
          simp only [zero_add, one_mul] at hi ⊢; omega
        | succ m im =>
          intro i h1 h2
          have e1 : (m + 1 + 1) * q = (m + 1) * q + q := by ring
          have e2 : (m + 1 + 1) * p = (m + 1) * p + p := by ring
          rw [e1] at h2 ⊢; rw [e2]
          rcases Nat.lt_or_ge i q with g | g
          · have a := im 0 (by omega) (by omega)
            have := low (k + i) (q - i)
            rw [show k + i + (q - i) = k + q by omega] at this
            simp only [add_zero] at a; omega
          · have a := im (i - q) (by omega) (by omega)
            have b := ih (i - q) (by omega)
            rw [show k + q + (i - q) = k + i by omega] at b
            omega
      have b := bound 18 (j + 1) le_rfl (by omega)
      have hB : P X (k + (j + 1)) + p + 4 < s + 20 * p := by omega
      have b1 := brk (j + 1) hB
      have e0 := ih j le_rfl
      set E := P X (k + q + (j + 1)) with hE
      have hE1 : P X (k + q + j) < E := SR.P_lt_succ X_pos _
      have hB1 : P X (k + j) < P X (k + (j + 1)) := SR.P_lt_succ X_pos _
      have hks : P X k ≤ P X (k + j) := SR.P_mono X_pos (by omega)
      rcases Nat.lt_trichotomy E (P X (k + (j + 1)) + p) with g | g | g
      · exfalso
        have c1 := X_break (k + q + j)
        rw [show k + q + j + 1 = k + q + (j + 1) by ring, ← hE] at c1
        have c2 := X_in (k := k + j) (t := E - p) (by omega)
          (by rw [show k + j + 1 = k + (j + 1) by ring]; omega)
        rw [per (E - p - 1) (by omega) (by omega), per (E - p) (by omega) (by omega),
          show E - p - 1 + p = E - 1 by omega, show E - p + p = E by omega] at c2
        exact c1 c2
      · exact g.symm
      · exact absurd (X_in (k := k + q + j) (by omega)
          (by rw [show k + q + j + 1 = k + q + (j + 1) by ring]; exact g)) b1
  refine ⟨q, k, by omega, hq0, fun u hu => ?_⟩
  have a := main (u + 1) (by omega) u (by omega)
  have b := main (u + 1) (by omega) (u + 1) le_rfl
  rw [← add_assoc, ← add_assoc, P_succ, P_succ] at b
  rw [show k + u + q = k + q + u by ring]; omega

/-- **No twentieth powers.** -/
theorem no_twentieth {p s : ℕ} (hp : 0 < p) : ¬ ∀ u < 19 * p, X (s + u) = X (s + u + p) := by
  have key : ∀ p s, ¬ Per p s := by
    intro p; induction p using Nat.strong_induction_on with
    | _ p ih => intro s h; obtain ⟨q, s', hq, h'⟩ := h.down; exact ih q hq s' h'
  exact fun h => key p s ⟨hp, fun u hu => h u (by omega)⟩

end CT
end Kol
