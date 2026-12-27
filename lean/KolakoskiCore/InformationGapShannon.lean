import Foundations
import KolakoskiCore.InformationGap

/-!
# information-gap: the Shannon steps, for finitely valued variables

The note's information-theoretic steps hold for any finitely valued random variables on a
probability space; the general conditioning on `Ξ` (a random measure) stays out of reach
(Mathlib has no entropy given a general σ-algebra). Here every variable, `Ξ` included, is
finitely valued, and the identities and inequalities are exactly the ones the proofs use.

* Theorem A.3: conditional uniformity of the offset gives `I(A_n; Ξ) = I(T_n; Ξ)`.
* Theorem A.2 (i): Jensen for `h₂` on the free part.
* Theorem A.2 (iii): conditioning on more lowers conditional entropy.
* Theorem B (1), (2): independence kills `I(A_n; Ξ_{n+1})`; one step of the chain rule
  `I(A; Ξ_i) = I(A; Ξ_{i+1}) + I(A; B_i | Ξ_{i+1})` when `Ξ_i ↔ (Ξ_{i+1}, B_i)`, and
  `I(A; B | Ξ') = H(B | Ξ') − H(B | Ξ', A)`.
* Theorem B (4) and Remark 5.2: `H(B | Ξ', A) ≤ H(B | Ξ', window)` and `I ≤ H`.
-/

open Finset Real MeasureTheory FiniteEntropy

namespace Kol.IG

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {α β γ δ : Type*}
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [Fintype δ] [MeasurableSpace δ] [MeasurableSingletonClass δ]

/-- **Theorem A.3, finite form.** Let `A = e (T, O)` for a bijection `e` (Lemma 1.6:
`A_n ↔ (T_n, offset)`). If the offset `O` is conditionally independent of `Ξ` given `T` (the note:
`P(offset = j | T_n = t, Ξ) = 1/L_t`, free of `Ξ`), then `I(A; Ξ) = I(T; Ξ)`. -/
theorem thmA3 [IsFiniteMeasure μ] {T : Ω → α} {O : Ω → β} {Ξ : Ω → γ}
    (hT : Measurable T) (hO : Measurable O) (hΞ : Measurable Ξ) (e : α × β ≃ δ)
    (hci : ∀ b c a, mass μ (fun ω => (O ω, Ξ ω, T ω)) (b, c, a) * mass μ T a =
      mass μ (fun ω => (O ω, T ω)) (b, a) * mass μ (fun ω => (Ξ ω, T ω)) (c, a)) :
    mutualInfo μ (fun ω => e (T ω, O ω)) Ξ = mutualInfo μ T Ξ := by
  rw [mutualInfo_comp_eq (X := fun ω => (T ω, O ω)) (hT.prodMk hO) hΞ e e.symm
    e.symm_apply_apply, mutualInfo_pair_of_condIndep hT hO hΞ hci]

/-- **Theorem A.2 (i), Jensen for `h₂`.** For weights `w ≥ 0` summing to `1` and `qᵢ ∈ [0, 1]`:
`∑ wᵢ h₂(qᵢ) ≤ h₂(∑ wᵢ qᵢ)` (the note's `E[1_{Lᶜ} h₂(π)] ≤ P(Lᶜ) h₂(E[π | Lᶜ])` after normalising
by `P(Lᶜ)`). -/
theorem thmA2_jensen {ι : Type*} (s : Finset ι) (w q : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) (hq : ∀ i ∈ s, q i ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i ∈ s, w i * h2 (q i) ≤ h2 (∑ i ∈ s, w i * q i) := by
  have h := strictConcave_binEntropy.concaveOn.le_map_sum hw h1 hq
  simp only [smul_eq_mul] at h
  have hl : 0 < log 2 := Real.log_pos one_lt_two
  unfold h2
  simp only [← mul_div_assoc]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h hl.le

/-- **Theorem A.2 (iii), finite form.** Conditioning on more lowers conditional entropy: since `Ξ_i`
and the window `Z_{i+1..i+b}` are functions of `(Ξ, Z_{i+1..n})`,
`H(c_i | Ξ, Z_{i+1..n}) ≤ H(c_i | Ξ_i, Z_{i+1..i+b})`. -/
theorem thmA2_condition_more [IsFiniteMeasure μ] {C : Ω → α} {Y : Ω → β} (hC : Measurable C)
    (hY : Measurable Y) (g : β → γ) :
    condEntropy μ C Y ≤ condEntropy μ C (fun ω => g (Y ω)) :=
  condEntropy_le_comp hC hY g

/-- **Theorem B (1), finite form.** Independence of `A_n` and `Ξ_{n+1}` gives
`I(A_n; Ξ_{n+1}) = 0`. -/
theorem thmB_step1 [IsProbabilityMeasure μ] {A : Ω → α} {Ξ : Ω → β} (hA : Measurable A)
    (hΞ : Measurable Ξ)
    (hind : ∀ a b, mass μ (fun ω => (A ω, Ξ ω)) (a, b) = mass μ A a * mass μ Ξ b) :
    mutualInfo μ A Ξ = 0 :=
  mutualInfo_eq_zero hA hΞ hind

/-- **Theorem B (2), one step, finite form.** If `Ξ_i = g (Ξ_{i+1}, B_i)` with `g` invertible
(Lemma 5.1), then `I(A; Ξ_i) = I(A; Ξ_{i+1}) + H(B_i | Ξ_{i+1}) − H(B_i | Ξ_{i+1}, A)`. Iterating
from `i = 0` to `n` and using (1) gives the note's sum. -/
theorem thmB_step2 [IsFiniteMeasure μ] {A : Ω → α} {Ξ' : Ω → β} {B : Ω → γ}
    (hA : Measurable A) (hΞ' : Measurable Ξ') (hB : Measurable B) (g : β × γ ≃ δ) :
    mutualInfo μ A (fun ω => g (Ξ' ω, B ω)) =
      mutualInfo μ A Ξ' + (condEntropy μ B Ξ' - condEntropy μ B (fun ω => (Ξ' ω, A ω))) := by
  have hg : Measurable fun ω => g (Ξ' ω, B ω) := Measurable.of_discrete.comp (hΞ'.prodMk hB)
  rw [mutualInfo_comm hA hg, mutualInfo_comp_eq (X := fun ω => (Ξ' ω, B ω)) (hΞ'.prodMk hB) hA
    g g.symm g.symm_apply_apply, ← mutualInfo_comm hA (hΞ'.prodMk hB),
    mutualInfo_pair_right hA hΞ' hB, condMutualInfo_eq_condEntropy_sub hA hB hΞ']

/-- **Theorem B (4), finite form.** Since the window `(Z_i, …, Z_{i+b})` is a function of `A_n`,
`H(B_i | Ξ_{i+1}, A_n) ≤ H(B_i | Ξ_{i+1}, Z_i, …, Z_{i+b})`. -/
theorem thmB_step4 [IsFiniteMeasure μ] {A : Ω → α} {Ξ' : Ω → β} {B : Ω → γ}
    (hA : Measurable A) (hΞ' : Measurable Ξ') (hB : Measurable B) (window : α → δ) :
    condEntropy μ B (fun ω => (Ξ' ω, A ω)) ≤ condEntropy μ B (fun ω => (Ξ' ω, window (A ω))) :=
  condEntropy_le_comp hB (hΞ'.prodMk hA) (fun x => (x.1, window x.2))

/-- **Remark 5.2, the Shannon half.** `I(A; Ξ) ≤ H(A)` (with `H(A) ≤ log |A|`). -/
theorem remark52 [IsFiniteMeasure μ] {A : Ω → α} {Ξ : Ω → β} (hA : Measurable A)
    (hΞ : Measurable Ξ) : mutualInfo μ A Ξ ≤ entropy μ A :=
  mutualInfo_le_entropy hA hΞ

end Kol.IG
