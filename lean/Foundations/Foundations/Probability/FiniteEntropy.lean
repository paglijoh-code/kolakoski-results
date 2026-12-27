/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Field

/-!
# Shannon inequalities for finite arrays of masses

Entropy inequalities for nonnegative finite arrays, stated with `Real.negMulLog` (natural
logarithms) and without normalisation. They are the combinatorial core of
`Foundations.Probability.Entropy`, which transfers them to finitely valued random variables.

## Main results

* `FiniteEntropy.gibbs`: `∑ negMulLog pᵢ ≤ ∑ −pᵢ log qᵢ + (∑ qᵢ − ∑ pᵢ)` when `qᵢ > 0` wherever
  `pᵢ > 0` (Gibbs' inequality).
* `FiniteEntropy.negMulLog_sum_le`: `negMulLog (∑ mᵢ) ≤ ∑ negMulLog mᵢ` for `mᵢ ≥ 0`.
* `FiniteEntropy.submodular`: for a nonnegative array `p a b c` with marginals `p_{ac}`, `p_{bc}`,
  `p_c`, `H(p) + H(p_c) ≤ H(p_{ac}) + H(p_{bc})` (nonnegativity of conditional mutual information).
* `FiniteEntropy.sum_negMulLog_le_log_card`: `∑ negMulLog pᵢ ≤ log |ι|` for a probability vector.

## Implementation notes

The definitions of entropy in this library follow the shape of the PFR project's
`ForMathlib/Entropy` (entropy, conditional entropy and mutual information of finitely valued random
variables), but the code is written independently and works with finite sums of masses.
-/

@[expose] public section

open Finset Real

namespace FiniteEntropy

variable {ι : Type*}

/-- Gibbs' inequality, one term: `negMulLog p + p log q ≤ q − p` for `p, q ≥ 0` with `q > 0`
when `p > 0`. -/
lemma negMulLog_add_mul_log_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p ≠ 0 → q ≠ 0) :
    negMulLog p + p * log q ≤ q - p := by
  rcases hp.eq_or_lt with h | h
  · subst h; simpa using hq
  · have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm (hpq h.ne'))
    have := Real.log_le_sub_one_of_pos (div_pos hq' h)
    rw [Real.log_div hq'.ne' h.ne'] at this
    have e : negMulLog p + p * log q = p * (log q - log p) := by
      rw [negMulLog]; ring
    rw [e]
    calc p * (log q - log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left this h.le
      _ = q - p := by field_simp

/-- **Gibbs' inequality.** For `p, q ≥ 0` with `qᵢ > 0` whenever `pᵢ > 0`:
`∑ negMulLog pᵢ ≤ ∑ −pᵢ log qᵢ + (∑ qᵢ − ∑ pᵢ)`. -/
theorem gibbs (s : Finset ι) (p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hpq : ∀ i ∈ s, p i ≠ 0 → q i ≠ 0) :
    ∑ i ∈ s, negMulLog (p i) ≤ ∑ i ∈ s, -(p i * log (q i)) + (∑ i ∈ s, q i - ∑ i ∈ s, p i) := by
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have := negMulLog_add_mul_log_le (hp i hi) (hq i hi) (hpq i hi)
  linarith

/-- `negMulLog` is subadditive on nonnegative reals: `negMulLog (∑ mᵢ) ≤ ∑ negMulLog mᵢ`. -/
theorem negMulLog_sum_le (s : Finset ι) (m : ι → ℝ) (hm : ∀ i ∈ s, 0 ≤ m i) :
    negMulLog (∑ i ∈ s, m i) ≤ ∑ i ∈ s, negMulLog (m i) := by
  set S := ∑ i ∈ s, m i
  have e : negMulLog S = ∑ i ∈ s, m i * (-log S) := by
    rw [← sum_mul, negMulLog]; ring
  rw [e]
  refine sum_le_sum fun i hi => ?_
  rcases (hm i hi).eq_or_lt with h | h
  · rw [← h]; simp
  · have hle : m i ≤ S := single_le_sum hm hi
    have := Real.log_le_log h hle
    rw [negMulLog]
    nlinarith

/-- The entropy of a probability vector is at most `log |ι|`. -/
theorem sum_negMulLog_le_log_card [Fintype ι] [Nonempty ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) : ∑ i, negMulLog (p i) ≤ log (Fintype.card ι) := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := gibbs univ p (fun _ => (Fintype.card ι : ℝ)⁻¹) (fun i _ => hp i)
    (fun _ _ => inv_nonneg.2 hc.le) (fun _ _ _ => inv_ne_zero hc.ne')
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne', h1, sub_self,
    add_zero, Real.log_inv, mul_neg, neg_neg, ← sum_mul, one_mul] at h
  exact h

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The cross-entropy of `p` against `p_{ac} p_{bc} / p_c` is `H(p_{ac}) + H(p_{bc}) − H(p_c)`. -/
lemma sum_neg_mul_log_marginals (p : α → β → γ → ℝ) (hp : ∀ a b c, 0 ≤ p a b c) :
    ∑ a, ∑ b, ∑ c, -(p a b c * log ((∑ b', p a b' c) * (∑ a', p a' b c) /
        ∑ a', ∑ b', p a' b' c)) =
      ∑ a, ∑ c, negMulLog (∑ b, p a b c) + ∑ b, ∑ c, negMulLog (∑ a, p a b c) -
        ∑ c, negMulLog (∑ a, ∑ b, p a b c) := by
  set pac : α → γ → ℝ := fun a c => ∑ b, p a b c
  set pbc : β → γ → ℝ := fun b c => ∑ a, p a b c
  set pc : γ → ℝ := fun c => ∑ a, ∑ b, p a b c
  have hpac : ∀ a c, 0 ≤ pac a c := fun a c => sum_nonneg fun b _ => hp a b c
  have le_ac : ∀ a b c, p a b c ≤ pac a c := fun a b c =>
    single_le_sum (f := fun b => p a b c) (fun b _ => hp a b c) (mem_univ b)
  have le_bc : ∀ a b c, p a b c ≤ pbc b c := fun a b c =>
    single_le_sum (f := fun a => p a b c) (fun a _ => hp a b c) (mem_univ a)
  have le_c : ∀ a c, pac a c ≤ pc c := fun a c =>
    single_le_sum (f := fun a => pac a c) (fun a _ => hpac a c) (mem_univ a)
  change ∑ a, ∑ b, ∑ c, -(p a b c * log (pac a c * pbc b c / pc c)) =
    ∑ a, ∑ c, negMulLog (pac a c) + ∑ b, ∑ c, negMulLog (pbc b c) - ∑ c, negMulLog (pc c)
  have hlog : ∀ a b c, p a b c * log (pac a c * pbc b c / pc c) =
      p a b c * log (pac a c) + p a b c * log (pbc b c) - p a b c * log (pc c) := by
    intro a b c
    rcases (hp a b c).eq_or_lt with h | h
    · rw [← h]; ring
    · have h1 := lt_of_lt_of_le h (le_ac a b c)
      have h2 := lt_of_lt_of_le h (le_bc a b c)
      have h3 := lt_of_lt_of_le h1 (le_c a c)
      rw [Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']; ring
  have Sac : ∑ a, ∑ b, ∑ c, p a b c * log (pac a c) = -∑ a, ∑ c, negMulLog (pac a c) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, negMulLog]; ring
  have Sbc : ∑ a, ∑ b, ∑ c, p a b c * log (pbc b c) = -∑ b, ∑ c, negMulLog (pbc b c) := by
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, negMulLog]; ring
  have Sc : ∑ a, ∑ b, ∑ c, p a b c * log (pc c) = -∑ c, negMulLog (pc c) := by
    rw [← sum_neg_distrib]
    have : ∀ a, ∑ b, ∑ c, p a b c * log (pc c) = ∑ c, (∑ b, p a b c) * log (pc c) := fun a => by
      rw [sum_comm]; exact sum_congr rfl fun c _ => (sum_mul ..).symm
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_mul, negMulLog]; ring
  simp only [neg_sub, hlog, sum_sub_distrib, sum_add_distrib, Sac, Sbc, Sc]
  ring

/-- **Submodularity of entropy** (finite form). For a nonnegative array `p : α → β → γ → ℝ` with
marginals `p_{ac} = ∑_b p`, `p_{bc} = ∑_a p` and `p_c = ∑_{a,b} p`:
`H(p) + H(p_c) ≤ H(p_{ac}) + H(p_{bc})`. -/
theorem submodular (p : α → β → γ → ℝ) (hp : ∀ a b c, 0 ≤ p a b c) :
    ∑ a, ∑ b, ∑ c, negMulLog (p a b c) + ∑ c, negMulLog (∑ a, ∑ b, p a b c) ≤
      ∑ a, ∑ c, negMulLog (∑ b, p a b c) + ∑ b, ∑ c, negMulLog (∑ a, p a b c) := by
  set pac : α → γ → ℝ := fun a c => ∑ b, p a b c
  set pbc : β → γ → ℝ := fun b c => ∑ a, p a b c
  set pc : γ → ℝ := fun c => ∑ a, ∑ b, p a b c
  have hpac : ∀ a c, 0 ≤ pac a c := fun a c => sum_nonneg fun b _ => hp a b c
  have hpbc : ∀ b c, 0 ≤ pbc b c := fun b c => sum_nonneg fun a _ => hp a b c
  have hpc : ∀ c, 0 ≤ pc c := fun c => sum_nonneg fun a _ => sum_nonneg fun b _ => hp a b c
  have hpc' : ∀ c, pc c = ∑ a, pac a c := fun c => rfl
  have hpc'' : ∀ c, pc c = ∑ b, pbc b c := fun c => by
    simp only [pc, pbc]; exact sum_comm
  -- positivity of the marginals at a positive entry
  have le_ac : ∀ a b c, p a b c ≤ pac a c := fun a b c =>
    single_le_sum (f := fun b => p a b c) (fun b _ => hp a b c) (mem_univ b)
  have le_bc : ∀ a b c, p a b c ≤ pbc b c := fun a b c =>
    single_le_sum (f := fun a => p a b c) (fun a _ => hp a b c) (mem_univ a)
  have le_c : ∀ a c, pac a c ≤ pc c := fun a c =>
    single_le_sum (f := fun a => pac a c) (fun a _ => hpac a c) (mem_univ a)
  set q : α × β × γ → ℝ := fun x => pac x.1 x.2.2 * pbc x.2.1 x.2.2 / pc x.2.2
  set P : α × β × γ → ℝ := fun x => p x.1 x.2.1 x.2.2
  have hP : ∀ x ∈ (univ : Finset (α × β × γ)), 0 ≤ P x := fun x _ => hp _ _ _
  have hQ : ∀ x ∈ (univ : Finset (α × β × γ)), 0 ≤ q x := fun x _ =>
    div_nonneg (mul_nonneg (hpac _ _) (hpbc _ _)) (hpc _)
  have hPQ : ∀ x ∈ (univ : Finset (α × β × γ)), P x ≠ 0 → q x ≠ 0 := by
    intro ⟨a, b, c⟩ _ h
    have h0 : 0 < p a b c := lt_of_le_of_ne (hp a b c) (Ne.symm h)
    have h1 := lt_of_lt_of_le h0 (le_ac a b c)
    have h2 := lt_of_lt_of_le h0 (le_bc a b c)
    have h3 := lt_of_lt_of_le h1 (le_c a c)
    exact (div_pos (mul_pos h1 h2) h3).ne'
  have G := gibbs univ P q hP hQ hPQ
  -- the three sums, rewritten as iterated sums
  have sum3 : ∀ f : α → β → γ → ℝ, ∑ x : α × β × γ, f x.1 x.2.1 x.2.2 = ∑ a, ∑ b, ∑ c, f a b c :=
    fun f => by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
  -- log q splits where `p > 0`
  have swap3 : ∀ f : α → β → γ → ℝ, ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
    intro f
    calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
          sum_congr rfl fun a _ => sum_comm
      _ = ∑ c, ∑ a, ∑ b, f a b c := sum_comm
  have Sq : ∑ x, q x = ∑ x, P x := by
    rw [sum3 (fun a b c => pac a c * pbc b c / pc c), sum3 p, swap3, swap3]
    have : ∀ c, ∑ a, ∑ b, pac a c * pbc b c / pc c = (∑ a, pac a c) * (∑ b, pbc b c) / pc c :=
      fun c => by rw [sum_mul_sum, sum_div]; exact sum_congr rfl fun a _ => (sum_div ..).symm
    simp only [this]
    change ∑ c, (∑ a, pac a c) * (∑ b, pbc b c) / pc c = ∑ c, pc c
    refine sum_congr rfl fun c _ => ?_
    rw [← hpc', ← hpc'']
    rcases (hpc c).eq_or_lt with h | h
    · rw [← h]; simp
    · field_simp
  rw [Sq, sub_self, add_zero, sum3 (fun a b c => negMulLog (p a b c)),
    sum3 (fun a b c => -(p a b c * log (pac a c * pbc b c / pc c)))] at G
  rw [sum_neg_mul_log_marginals p hp] at G
  change _ + ∑ c, negMulLog (pc c) ≤ ∑ a, ∑ c, negMulLog (pac a c) + ∑ b, ∑ c, negMulLog (pbc b c)
  linarith

/-- **Equality in submodularity under conditional independence.** If
`p a b c · p_c = p_{ac} · p_{bc}` for all `a, b, c`, then
`H(p) + H(p_c) = H(p_{ac}) + H(p_{bc})`. -/
theorem submodular_eq (p : α → β → γ → ℝ) (hp : ∀ a b c, 0 ≤ p a b c)
    (hci : ∀ a b c, p a b c * ∑ a', ∑ b', p a' b' c = (∑ b', p a b' c) * ∑ a', p a' b c) :
    ∑ a, ∑ b, ∑ c, negMulLog (p a b c) + ∑ c, negMulLog (∑ a, ∑ b, p a b c) =
      ∑ a, ∑ c, negMulLog (∑ b, p a b c) + ∑ b, ∑ c, negMulLog (∑ a, p a b c) := by
  have key : ∀ a b c, negMulLog (p a b c) = -(p a b c * log ((∑ b', p a b' c) *
      (∑ a', p a' b c) / ∑ a', ∑ b', p a' b' c)) := by
    intro a b c
    have hpc : 0 ≤ ∑ a', ∑ b', p a' b' c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _ _
    rcases hpc.eq_or_lt with h | h
    · have hle : p a b c ≤ ∑ a', ∑ b', p a' b' c :=
        (single_le_sum (f := fun b' => p a b' c) (fun _ _ => hp _ _ _) (mem_univ b)).trans
          (single_le_sum (f := fun a' => ∑ b', p a' b' c)
            (fun _ _ => sum_nonneg fun _ _ => hp _ _ _) (mem_univ a))
      have : p a b c = 0 := le_antisymm (h ▸ hle) (hp a b c)
      simp [this]
    · rw [← hci a b c, mul_div_assoc, div_self h.ne', mul_one, negMulLog]; ring
  simp only [key, sum_neg_mul_log_marginals p hp]
  ring
