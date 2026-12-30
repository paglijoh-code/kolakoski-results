import Mathlib.Data.List.SplitBy
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Nat

/-! mixed-alphabets: the definitions of Section 1 in their published form. Smooth words are those of
Cassaigne and Henry, arXiv:2611.38850v2, Definitions 1.12 and 1.14, for the alphabet {1, b}. -/
namespace SmoothWords
open Finset MeasureTheory

/-- The position at which run number `n` starts, if the runs have the lengths `y 0, y 1, …`:
the sum `y 0 + ⋯ + y (n - 1)`. Runs and positions are numbered from 0. -/
def runStart (y : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, y i

/-- `y` is the derivative `D(x)` of `x` over the alphabet `{1, b}`: every term of `y` is `1` or `b`,
and `y n` is the length of run number `n` of `x`. A run is a maximal block of equal letters: the
`y n` letters from position `runStart y n` on are equal, and the next letter is different. -/
def IsDerivative (b : ℕ) (x y : ℕ → ℕ) : Prop :=
  (∀ n, y n = 1 ∨ y n = b) ∧ ∀ n, 0 < y n ∧
    (∀ j < y n, x (runStart y n + j) = x (runStart y n)) ∧
    x (runStart y (n + 1)) ≠ x (runStart y n)

/-- `x` is a smooth sequence over `{1, b}`: it has the letters `1` and `b`, and the derivative can be
taken infinitely often, so that there are sequences `x = r 0, r 1, r 2, …` in which each one is the
derivative of the one before. -/
def IsSmooth (b : ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ n, x n = 1 ∨ x n = b) ∧ ∃ r : ℕ → ℕ → ℕ, r 0 = x ∧ ∀ i, IsDerivative b (r i) (r (i + 1))

/-- `x` is a sequence over `{1, b}` that starts with `b`, its derivative starts with `1`, and its
second derivative is `x` itself. -/
def IsPeriodTwo (b : ℕ) (x : ℕ → ℕ) : Prop :=
  (∀ n, x n = 1 ∨ x n = b) ∧ x 0 = b ∧
    ∃ y, IsDerivative b x y ∧ y 0 = 1 ∧ IsDerivative b y x

/-- The lengths of the runs of a finite word, from left to right. -/
def runLengths (w : List ℕ) : List ℕ := (w.splitBy (· == ·)).map List.length

/-- What the first or last run of a finite word, of length `p`, contributes to the finite derivative
over `{1, b}`: nothing if `p ≤ 1`, and the letter `b` if `p > 1`. -/
def cut (b p : ℕ) : List ℕ := if p ≤ 1 then [] else [b]

/-- The finite derivative over `{1, b}`, as a function of the list of run lengths: the lengths
`p₁, p₂, …, pₙ` become the word `cut(p₁) p₂ … pₙ₋₁ cut(pₙ)`. One run gives `cut(p₁)`, and the
empty word gives the empty word. -/
def cutEnds (b : ℕ) : List ℕ → List ℕ
  | [] => []
  | [p] => cut b p
  | p :: q :: l => cut b p ++ (q :: l).dropLast ++ cut b ((q :: l).getLast (List.cons_ne_nil q l))

/-- The finite derivative of a word over `{1, b}`. -/
def finiteDerivative (b : ℕ) (w : List ℕ) : List ℕ := cutEnds b (runLengths w)

/-- A finite word is derivable over `{1, b}` if its letters are `1` and `b`, no run is longer than
`b`, and every run except the first and the last has length `1` or `b`. -/
def IsDerivable (b : ℕ) (w : List ℕ) : Prop :=
  (∀ a ∈ w, a = 1 ∨ a = b) ∧ (∀ p ∈ runLengths w, p ≤ b) ∧
    ∀ p ∈ (runLengths w).tail.dropLast, p = 1 ∨ p = b

/-- A finite word is a smooth word over `{1, b}` if it can be derived infinitely often. -/
def IsSmoothWord (b : ℕ) (w : List ℕ) : Prop := ∀ n, IsDerivable b ((finiteDerivative b)^[n] w)

/-- The factor of `x` of length `n` that starts at position `a`. -/
def factor (x : ℕ → ℕ) (a n : ℕ) : List ℕ := (List.range n).map fun j => x (a + j)

/-- The set `L(x)` of the factors of `x`. -/
def language (x : ℕ → ℕ) : Set (List ℕ) := {w | ∃ a n, w = factor x a n}

/-- The sequence with the letters `1` and `b` exchanged. -/
def complement (b : ℕ) (x : ℕ → ℕ) : ℕ → ℕ := fun n => if x n = 1 then b else 1

/-- `x` is morphic: it is the image, under a map `g` of letters, of the infinite word `y` that is the
limit of the iterates `θⁿ(z)` of a substitution `θ` on a finite alphabet, where `θ(z)` begins with
`z` and the lengths of the iterates are unbounded. -/
def IsMorphic (x : ℕ → ℕ) : Prop :=
  ∃ (S : Type) (_ : Finite S) (θ : S → List S) (z : S) (g : S → ℕ) (y : ℕ → S),
    (∃ l, θ z = z :: l) ∧ (∀ n, ∃ m, n < ((List.flatMap θ)^[m] [z]).length) ∧
    (∀ m i, ∀ h : i < ((List.flatMap θ)^[m] [z]).length, ((List.flatMap θ)^[m] [z])[i] = y i) ∧
    ∀ n, x n = g (y n)

/-- `x` is linearly recurrent: there is a constant `L` such that every factor of `x` of length `n ≥ 1`
stands in every factor of `x` of length `L n`. -/
def IsLinearlyRecurrent (x : ℕ → ℕ) : Prop :=
  ∃ L : ℕ, ∀ n ≥ 1, ∀ a d, ∃ e, d ≤ e ∧ e + n ≤ d + L * n ∧ factor x e n = factor x a n

/-- The letter `b` has the uniform frequency `f` in `x`: the share of the letters `b` in a factor of
length `n` tends to `f` as `n` tends to infinity, uniformly in the position of the factor. -/
def HasUniformFrequency (b : ℕ) (x : ℕ → ℕ) (f : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a, |((factor x a n).count b : ℝ) - f * n| ≤ ε * n

/-- The space `X` of all two-sided sequences whose finite factors are smooth words over `{1, b}`. -/
def smoothShift (b : ℕ) : Set (ℤ → ℕ) :=
  {z | ∀ (p : ℤ) (n : ℕ), IsSmoothWord b ((List.range n).map fun j : ℕ => z (p + j))}

/-- The shift map on two-sided sequences. -/
def shift (z : ℤ → ℕ) : ℤ → ℕ := fun p => z (p + 1)

/-- A subshift: a nonempty closed set of two-sided sequences that the shift maps onto itself. The
topology is the product topology with discrete letters. -/
def IsSubshift (S : Set (ℤ → ℕ)) : Prop := S.Nonempty ∧ IsClosed S ∧ shift '' S = S

/-- `μ` is a probability measure on the two-sided sequences that is invariant under the shift and
gives `S` the measure 1. The σ-algebra is the product σ-algebra with discrete letters. -/
def IsInvariantOn (S : Set (ℤ → ℕ)) (μ : Measure (ℤ → ℕ)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ ∧ μ S = 1

end SmoothWords
