/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Foundations.Probability.FiniteEntropy
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Shannon entropy of finitely valued random variables

For a probability measure `μ` and random variables with values in finite types, in nats:

* `FiniteEntropy.entropy μ X = ∑ₐ negMulLog (μ (X = a))`, written `H[X]` below;
* `condEntropy μ X Y = H[X, Y] − H[Y]`;
* `mutualInfo μ X Y = H[X] + H[Y] − H[X, Y]`;
* `condMutualInfo μ X Y Z = H[X, Z] + H[Y, Z] − H[X, Y, Z] − H[Z]`.

Conditional entropy and the mutual informations are *defined* by the chain rule; the content is in
the inequalities.

## Main results

* `entropy_nonneg`, `entropy_le_log_card`;
* `entropy_comp_le` (`H[g ∘ X] ≤ H[X]`) and `entropy_comp_eq` (equality for a left-invertible `g`);
* `condMutualInfo_nonneg` (`I[X : Y | Z] ≥ 0`, submodularity), and from it `mutualInfo_nonneg`,
  `condEntropy_nonneg`, `condEntropy_le_entropy`, `entropy_pair_le`;
* `condMutualInfo_eq_zero` (conditional independence) and `mutualInfo_eq_zero` (independence);
* `mutualInfo_comp_le` (data processing for a function of `X`), `mutualInfo_comp_eq`,
  `mutualInfo_le_entropy`, `mutualInfo_comm`, `condMutualInfo_comm`;
* `mutualInfo_pair` (`I[(T, O) : Ξ] = I[T : Ξ] + I[O : Ξ | T]`), `mutualInfo_pair_right`,
  `mutualInfo_pair_of_condIndep`;
* `condEntropy_le_comp` (`H[X | Y] ≤ H[X | g ∘ Y]`), `condMutualInfo_eq_condEntropy_sub`.

## Implementation notes

The PFR project's `ForMathlib/Entropy` builds the same notions with conditional measures; this
file is written independently and reduces every inequality to
`Foundations.Probability.FiniteEntropy`.
-/

@[expose] public section

open Finset Real MeasureTheory

namespace FiniteEntropy

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {α β γ : Type*}
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
  [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- The mass `μ (X = a)` as a real number. -/
noncomputable def mass (X : Ω → α) (a : α) : ℝ := μ.real (X ⁻¹' {a})

/-- Shannon entropy (in nats) of a finitely valued random variable. -/
noncomputable def entropy (X : Ω → α) : ℝ := ∑ a, negMulLog (mass μ X a)

/-- Conditional entropy, `H[X | Y] = H[X, Y] − H[Y]`. -/
noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropy μ (fun ω => (X ω, Y ω)) - entropy μ Y

/-- Mutual information, `I[X : Y] = H[X] + H[Y] − H[X, Y]`. -/
noncomputable def mutualInfo (X : Ω → α) (Y : Ω → β) : ℝ :=
  entropy μ X + entropy μ Y - entropy μ (fun ω => (X ω, Y ω))

/-- Conditional mutual information, `I[X : Y | Z] = H[X, Z] + H[Y, Z] − H[X, Y, Z] − H[Z]`. -/
noncomputable def condMutualInfo (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  entropy μ (fun ω => (X ω, Z ω)) + entropy μ (fun ω => (Y ω, Z ω)) -
    entropy μ (fun ω => (X ω, Y ω, Z ω)) - entropy μ Z

variable {μ}

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma mass_nonneg (X : Ω → α) (a : α) : 0 ≤ mass μ X a := measureReal_nonneg

omit [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- The mass of a function of `X` is the sum of the masses over the fibre. -/
lemma mass_comp [IsFiniteMeasure μ] [DecidableEq β] {X : Ω → α} (hX : Measurable X)
    (g : α → β) (y : β) :
    mass μ (fun ω => g (X ω)) y = ∑ x ∈ univ.filter (fun x => g x = y), mass μ X x := by
  unfold mass
  rw [sum_measureReal_preimage_singleton _ (fun x _ => hX (measurableSet_singleton x))]
  congr 1
  ext ω; simp

lemma sum_mass [IsProbabilityMeasure μ] {X : Ω → α} (hX : Measurable X) : ∑ a, mass μ X a = 1 := by
  unfold mass
  rw [sum_measureReal_preimage_singleton _ (fun x _ => hX (measurableSet_singleton x))]
  simp

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] in
lemma mass_le_one [IsProbabilityMeasure μ] (X : Ω → α) (a : α) : mass μ X a ≤ 1 :=
  measureReal_le_one

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem entropy_nonneg [IsProbabilityMeasure μ] (X : Ω → α) : 0 ≤ entropy μ X :=
  sum_nonneg fun a _ => negMulLog_nonneg (mass_nonneg X a) (mass_le_one X a)

/-- `H[X] ≤ log |α|`. -/
theorem entropy_le_log_card [IsProbabilityMeasure μ] [Nonempty α] {X : Ω → α}
    (hX : Measurable X) : entropy μ X ≤ log (Fintype.card α) :=
  sum_negMulLog_le_log_card _ (mass_nonneg X) (sum_mass hX)

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- The entropy of a constant is `0`. -/
@[simp] theorem entropy_const [IsProbabilityMeasure μ] (c : α) :
    entropy μ (fun _ : Ω => c) = 0 := by
  classical
  unfold entropy mass
  refine sum_eq_zero fun a _ => ?_
  by_cases h : c = a
  · subst h; simp
  · simp [h]

omit [MeasurableSpace β] [MeasurableSingletonClass β] in
/-- **Data processing for entropy.** `H[g ∘ X] ≤ H[X]`. -/
theorem entropy_comp_le [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X) (g : α → β) :
    entropy μ (fun ω => g (X ω)) ≤ entropy μ X := by
  classical
  unfold entropy
  simp only [mass_comp hX g]
  calc ∑ y, negMulLog (∑ x ∈ univ.filter (fun x => g x = y), mass μ X x)
      ≤ ∑ y, ∑ x ∈ univ.filter (fun x => g x = y), negMulLog (mass μ X x) :=
        sum_le_sum fun y _ => negMulLog_sum_le _ _ fun x _ => mass_nonneg X x
    _ = ∑ x, negMulLog (mass μ X x) := sum_fiberwise univ g _

/-- `H[g ∘ X] = H[X]` when `g` has a left inverse. -/
theorem entropy_comp_eq [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X) (g : α → β)
    (g' : β → α) (hg : ∀ x, g' (g x) = x) :
    entropy μ (fun ω => g (X ω)) = entropy μ X := by
  refine le_antisymm (entropy_comp_le hX g) ?_
  have := entropy_comp_le (μ := μ) (X := fun ω => g (X ω))
    (Measurable.of_discrete.comp hX) g'
  simpa only [hg] using this

/-- `H[X, Y] = H[Y, X]`. -/
theorem entropy_pair_comm [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) : entropy μ (fun ω => (X ω, Y ω)) = entropy μ (fun ω => (Y ω, X ω)) :=
  (entropy_comp_eq (hX.prodMk hY) Prod.swap Prod.swap fun _ => rfl).symm

lemma mass_pair_left [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (a : α) (c : γ) :
    mass μ (fun ω => (X ω, Z ω)) (a, c) = ∑ b, mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) := by
  classical
  rw [show (fun ω => (X ω, Z ω)) =
      fun ω => (fun x : α × β × γ => (x.1, x.2.2)) (X ω, Y ω, Z ω) from rfl,
    mass_comp (hX.prodMk (hY.prodMk hZ)) (fun x : α × β × γ => (x.1, x.2.2))]
  refine sum_nbij' (fun x => x.2.1) (fun b => (a, b, c)) ?_ ?_ ?_ ?_ ?_ <;> simp_all

lemma mass_pair_right [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (b : β) (c : γ) :
    mass μ (fun ω => (Y ω, Z ω)) (b, c) = ∑ a, mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) := by
  classical
  rw [show (fun ω => (Y ω, Z ω)) =
      fun ω => (fun x : α × β × γ => (x.2.1, x.2.2)) (X ω, Y ω, Z ω) from rfl,
    mass_comp (hX.prodMk (hY.prodMk hZ)) (fun x : α × β × γ => (x.2.1, x.2.2))]
  refine sum_nbij' (fun x => x.1) (fun a => (a, b, c)) ?_ ?_ ?_ ?_ ?_ <;> simp_all

lemma mass_third [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (c : γ) :
    mass μ Z c = ∑ a, ∑ b, mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) := by
  classical
  rw [show Z = fun ω => (fun x : α × β × γ => x.2.2) (X ω, Y ω, Z ω) from rfl,
    mass_comp (hX.prodMk (hY.prodMk hZ)) (fun x : α × β × γ => x.2.2), ← Fintype.sum_prod_type']
  refine sum_nbij' (fun x => (x.1, x.2.1)) (fun ab => (ab.1, ab.2, c)) ?_ ?_ ?_ ?_ ?_ <;>
    simp_all

/-- `I[X : Y | Z]` written through the masses `p a b c = μ (X = a, Y = b, Z = c)`. -/
lemma condMutualInfo_eq_sums [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfo μ X Y Z =
      (∑ a, ∑ c, negMulLog (∑ b, mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c)) +
        ∑ b, ∑ c, negMulLog (∑ a, mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c))) -
      (∑ a, ∑ b, ∑ c, negMulLog (mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c)) +
        ∑ c, negMulLog (∑ a, ∑ b, mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c))) := by
  unfold condMutualInfo entropy
  simp only [Fintype.sum_prod_type, mass_pair_left hX hY hZ, mass_pair_right hX hY hZ,
    mass_third hX hY hZ]
  ring

/-- **Submodularity**: `I[X : Y | Z] ≥ 0`. -/
theorem condMutualInfo_nonneg [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    0 ≤ condMutualInfo μ X Y Z := by
  rw [condMutualInfo_eq_sums (μ := μ) hX hY hZ, sub_nonneg]
  exact submodular _ fun a b c => mass_nonneg _ (a, b, c)

/-- **Conditional independence gives `I[X : Y | Z] = 0`.** The hypothesis is
`μ(X = a, Y = b, Z = c) · μ(Z = c) = μ(X = a, Z = c) · μ(Y = b, Z = c)`. -/
theorem condMutualInfo_eq_zero [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hci : ∀ a b c, mass μ (fun ω => (X ω, Y ω, Z ω)) (a, b, c) * mass μ Z c =
      mass μ (fun ω => (X ω, Z ω)) (a, c) * mass μ (fun ω => (Y ω, Z ω)) (b, c)) :
    condMutualInfo μ X Y Z = 0 := by
  rw [condMutualInfo_eq_sums (μ := μ) hX hY hZ, sub_eq_zero]
  refine (submodular_eq _ (fun a b c => mass_nonneg _ (a, b, c)) fun a b c => ?_).symm
  have e := hci a b c
  rwa [mass_third hX hY hZ, mass_pair_left hX hY hZ, mass_pair_right hX hY hZ] at e

/-- `H[X, Y] ≤ H[X] + H[Y]`, i.e. `I[X : Y] ≥ 0`. -/
theorem mutualInfo_nonneg [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) : 0 ≤ mutualInfo μ X Y := by
  have h := condMutualInfo_nonneg (μ := μ) hX hY (measurable_const (a := ()))
  unfold condMutualInfo at h
  have e1 : entropy μ (fun ω => (X ω, ())) = entropy μ X :=
    entropy_comp_eq hX (fun a => (a, ())) Prod.fst fun _ => rfl
  have e2 : entropy μ (fun ω => (Y ω, ())) = entropy μ Y :=
    entropy_comp_eq hY (fun a => (a, ())) Prod.fst fun _ => rfl
  have e3 : entropy μ (fun ω => (X ω, Y ω, ())) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_comp_eq (hX.prodMk hY) (fun x => (x.1, x.2, ())) (fun x => (x.1, x.2.1))
      fun _ => rfl
  rw [e1, e2, e3, entropy_const] at h
  unfold mutualInfo
  linarith

/-- `H[X, Y] ≤ H[X] + H[Y]`. -/
theorem entropy_pair_le [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) : entropy μ (fun ω => (X ω, Y ω)) ≤ entropy μ X + entropy μ Y := by
  have := mutualInfo_nonneg (μ := μ) hX hY
  unfold mutualInfo at this
  linarith

/-- `H[X | Y] ≥ 0`. -/
theorem condEntropy_nonneg [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) : 0 ≤ condEntropy μ X Y := by
  have := entropy_comp_le (μ := μ) (hX.prodMk hY) Prod.snd
  unfold condEntropy
  linarith

/-- Conditioning does not increase entropy: `H[X | Y] ≤ H[X]`. -/
theorem condEntropy_le_entropy [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) : condEntropy μ X Y ≤ entropy μ X := by
  have := mutualInfo_nonneg (μ := μ) hX hY
  unfold mutualInfo at this
  unfold condEntropy
  linarith

/-- **Data processing.** `I[g ∘ X : Y] ≤ I[X : Y]`. -/
theorem mutualInfo_comp_le [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) (g : α → γ) : mutualInfo μ (fun ω => g (X ω)) Y ≤ mutualInfo μ X Y := by
  have hg : Measurable fun ω => g (X ω) := Measurable.of_discrete.comp hX
  have h := condMutualInfo_nonneg (μ := μ) hX hY hg
  unfold condMutualInfo at h
  have e1 : entropy μ (fun ω => (X ω, g (X ω))) = entropy μ X :=
    entropy_comp_eq hX (fun a => (a, g a)) Prod.fst fun _ => rfl
  have e2 : entropy μ (fun ω => (X ω, Y ω, g (X ω))) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_comp_eq (hX.prodMk hY) (fun x => (x.1, x.2, g x.1)) (fun x => (x.1, x.2.1))
      fun _ => rfl
  rw [e1, e2, entropy_pair_comm hY hg] at h
  unfold mutualInfo
  linarith

/-- **Chain rule for mutual information.** `I[(T, O) : Ξ] = I[T : Ξ] + I[O : Ξ | T]`. -/
theorem mutualInfo_pair [IsFiniteMeasure μ] {T : Ω → α} {O : Ω → β} {Ξ : Ω → γ}
    (hT : Measurable T) (hO : Measurable O) (hΞ : Measurable Ξ) :
    mutualInfo μ (fun ω => (T ω, O ω)) Ξ = mutualInfo μ T Ξ + condMutualInfo μ O Ξ T := by
  unfold mutualInfo condMutualInfo
  have e1 : entropy μ (fun ω => (O ω, T ω)) = entropy μ (fun ω => (T ω, O ω)) :=
    entropy_pair_comm hO hT
  have e2 : entropy μ (fun ω => (Ξ ω, T ω)) = entropy μ (fun ω => (T ω, Ξ ω)) :=
    entropy_pair_comm hΞ hT
  have e3 : entropy μ (fun ω => (O ω, Ξ ω, T ω)) = entropy μ (fun ω => ((T ω, O ω), Ξ ω)) :=
    (entropy_comp_eq (hO.prodMk (hΞ.prodMk hT)) (fun x => ((x.2.2, x.1), x.2.1))
      (fun x => (x.1.2, x.2, x.1.1)) fun _ => rfl).symm
  rw [e1, e2, e3]
  ring

/-- **Part 3 of a chain-rule argument.** If `O` and `Ξ` are conditionally independent given `T`,
then `I[(T, O) : Ξ] = I[T : Ξ]`. -/
theorem mutualInfo_pair_of_condIndep [IsFiniteMeasure μ] {T : Ω → α} {O : Ω → β} {Ξ : Ω → γ}
    (hT : Measurable T) (hO : Measurable O) (hΞ : Measurable Ξ)
    (hci : ∀ b c a, mass μ (fun ω => (O ω, Ξ ω, T ω)) (b, c, a) * mass μ T a =
      mass μ (fun ω => (O ω, T ω)) (b, a) * mass μ (fun ω => (Ξ ω, T ω)) (c, a)) :
    mutualInfo μ (fun ω => (T ω, O ω)) Ξ = mutualInfo μ T Ξ := by
  rw [mutualInfo_pair hT hO hΞ, condMutualInfo_eq_zero hO hΞ hT hci, add_zero]

/-- Mutual information is unchanged under a left-invertible relabelling of `X`. -/
theorem mutualInfo_comp_eq [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) (g : α → γ) (g' : γ → α) (hg : ∀ x, g' (g x) = x) :
    mutualInfo μ (fun ω => g (X ω)) Y = mutualInfo μ X Y := by
  unfold mutualInfo
  rw [entropy_comp_eq hX g g' hg,
    entropy_comp_eq (X := fun ω => (X ω, Y ω)) (hX.prodMk hY) (fun x => (g x.1, x.2))
      (fun x => (g' x.1, x.2)) fun x => by simp [hg]]

/-- `I[X : Y] ≤ H[X]`. -/
theorem mutualInfo_le_entropy [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) : mutualInfo μ X Y ≤ entropy μ X := by
  have := entropy_comp_le (μ := μ) (hX.prodMk hY) Prod.snd
  unfold mutualInfo
  linarith

/-- `I[X : Y] = I[Y : X]`. -/
theorem mutualInfo_comm [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) : mutualInfo μ X Y = mutualInfo μ Y X := by
  unfold mutualInfo
  rw [entropy_pair_comm hX hY]
  ring

/-- `I[X : Y | Z] = I[Y : X | Z]`. -/
theorem condMutualInfo_comm [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMutualInfo μ X Y Z = condMutualInfo μ Y X Z := by
  unfold condMutualInfo
  rw [entropy_comp_eq (X := fun ω => (X ω, Y ω, Z ω)) (hX.prodMk (hY.prodMk hZ))
    (fun x => (x.2.1, x.1, x.2.2)) (fun x => (x.2.1, x.1, x.2.2)) fun _ => rfl |>.symm]
  ring

/-- **Chain rule in the second argument.** `I[A : (Ξ', B)] = I[A : Ξ'] + I[A : B | Ξ']`. -/
theorem mutualInfo_pair_right [IsFiniteMeasure μ] {A : Ω → α} {Ξ : Ω → β} {B : Ω → γ}
    (hA : Measurable A) (hΞ : Measurable Ξ) (hB : Measurable B) :
    mutualInfo μ A (fun ω => (Ξ ω, B ω)) = mutualInfo μ A Ξ + condMutualInfo μ A B Ξ := by
  rw [mutualInfo_comm hA (hΞ.prodMk hB), mutualInfo_pair hΞ hB hA, mutualInfo_comm hΞ hA,
    condMutualInfo_comm hB hA hΞ]

/-- **Independence gives `I[X : Y] = 0`.** The hypothesis is
`μ(X = a, Y = b) = μ(X = a) · μ(Y = b)`. -/
theorem mutualInfo_eq_zero [IsProbabilityMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) (hind : ∀ a b, mass μ (fun ω => (X ω, Y ω)) (a, b) =
      mass μ X a * mass μ Y b) : mutualInfo μ X Y = 0 := by
  have e1 : entropy μ (fun ω => (X ω, ())) = entropy μ X :=
    entropy_comp_eq hX (fun a => (a, ())) Prod.fst fun _ => rfl
  have e2 : entropy μ (fun ω => (Y ω, ())) = entropy μ Y :=
    entropy_comp_eq hY (fun a => (a, ())) Prod.fst fun _ => rfl
  have e3 : entropy μ (fun ω => (X ω, Y ω, ())) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_comp_eq (hX.prodMk hY) (fun x => (x.1, x.2, ())) (fun x => (x.1, x.2.1))
      fun _ => rfl
  have h := condMutualInfo_eq_zero (μ := μ) hX hY (measurable_const (a := ())) fun a b c => by
    have p1 : (fun ω => (X ω, Y ω, c)) ⁻¹' {(a, b, c)} = (fun ω => (X ω, Y ω)) ⁻¹' {(a, b)} := by
      ext; simp
    have p2 : (fun ω => (X ω, c)) ⁻¹' {(a, c)} = X ⁻¹' {a} := by ext; simp
    have p3 : (fun ω => (Y ω, c)) ⁻¹' {(b, c)} = Y ⁻¹' {b} := by ext; simp
    have p4 : (fun _ : Ω => c) ⁻¹' {c} = Set.univ := by ext; simp
    have := hind a b
    simp only [mass] at this ⊢
    rw [p1, p2, p3, p4, probReal_univ, mul_one, this]
  unfold condMutualInfo at h
  rw [e1, e2, e3, entropy_const] at h
  unfold mutualInfo
  linarith

/-- Conditioning on more does not increase entropy: `H[X | Y] ≤ H[X | g ∘ Y]`. -/
theorem condEntropy_le_comp [IsFiniteMeasure μ] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) (g : β → γ) :
    condEntropy μ X Y ≤ condEntropy μ X (fun ω => g (Y ω)) := by
  have hg : Measurable fun ω => g (Y ω) := Measurable.of_discrete.comp hY
  have h := condMutualInfo_nonneg (μ := μ) hX hY hg
  unfold condMutualInfo at h
  have e1 : entropy μ (fun ω => (Y ω, g (Y ω))) = entropy μ Y :=
    entropy_comp_eq hY (fun b => (b, g b)) Prod.fst fun _ => rfl
  have e2 : entropy μ (fun ω => (X ω, Y ω, g (Y ω))) = entropy μ (fun ω => (X ω, Y ω)) :=
    entropy_comp_eq (hX.prodMk hY) (fun x => (x.1, x.2, g x.2)) (fun x => (x.1, x.2.1))
      fun _ => rfl
  rw [e1, e2] at h
  unfold condEntropy
  linarith

/-- `I[A : B | Ξ] = H[B | Ξ] − H[B | (Ξ, A)]`. -/
theorem condMutualInfo_eq_condEntropy_sub [IsFiniteMeasure μ] {A : Ω → α} {B : Ω → β}
    {Ξ : Ω → γ} (hA : Measurable A) (hB : Measurable B) (hΞ : Measurable Ξ) :
    condMutualInfo μ A B Ξ =
      condEntropy μ B Ξ - condEntropy μ B (fun ω => (Ξ ω, A ω)) := by
  unfold condMutualInfo condEntropy
  have e1 : entropy μ (fun ω => (B ω, Ξ ω, A ω)) = entropy μ (fun ω => (A ω, B ω, Ξ ω)) :=
    (entropy_comp_eq (hB.prodMk (hΞ.prodMk hA)) (fun x => (x.2.2, x.1, x.2.1))
      (fun x => (x.2.1, x.2.2, x.1)) fun _ => rfl).symm
  rw [e1, entropy_pair_comm hΞ hA]
  ring

end FiniteEntropy
