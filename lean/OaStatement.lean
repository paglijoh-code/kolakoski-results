import Mathlib.Data.List.SplitBy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! relatives/odd-alphabet-complexity: the published definitions, for words written with the letters
a and b themselves. -/
namespace OddSmoothWords
open Filter Topology Asymptotics

/-- The lengths of the runs of a word, from left to right. A run is a maximal block of equal
letters. -/
def runLengths (w : List ℕ) : List ℕ := (w.splitBy (· == ·)).map List.length

/-- What the first or last run of a word, of length `p`, contributes to the derivative over `{a, b}`:
nothing if `p ≤ a`, and the letter `b` if `p > a`. -/
def cut (a b p : ℕ) : List ℕ := if p ≤ a then [] else [b]

/-- The derivative over `{a, b}`, as a function of the list of run lengths: the lengths
`p₁, p₂, …, pᵣ` become the word `cut(p₁) p₂ … pᵣ₋₁ cut(pᵣ)`. One run gives `cut(p₁)`, and the empty
word gives the empty word. -/
def cutEnds (a b : ℕ) : List ℕ → List ℕ
  | [] => []
  | [p] => cut a b p
  | p :: q :: l =>
    cut a b p ++ (q :: l).dropLast ++ cut a b ((q :: l).getLast (List.cons_ne_nil q l))

/-- The derivative `D(w)` of a word over `{a, b}`. -/
def derivative (a b : ℕ) (w : List ℕ) : List ℕ := cutEnds a b (runLengths w)

/-- A word is derivable over `{a, b}` if its letters are `a` and `b`, no run is longer than `b`, and
every run except the first and the last has length `a` or `b`. -/
def IsDerivable (a b : ℕ) (w : List ℕ) : Prop :=
  (∀ x ∈ w, x = a ∨ x = b) ∧ (∀ p ∈ runLengths w, p ≤ b) ∧
    ∀ p ∈ (runLengths w).tail.dropLast, p = a ∨ p = b

/-- A word is smooth over `{a, b}` if it can be derived infinitely often. -/
def IsSmooth (a b : ℕ) (w : List ℕ) : Prop := ∀ n, IsDerivable a b ((derivative a b)^[n] w)

/-- The complexity `p(n)`: the number of smooth words of length `n` over `{a, b}`. -/
noncomputable def complexity (a b n : ℕ) : ℕ := {w : List ℕ | w.length = n ∧ IsSmooth a b w}.ncard

/-- The exponent `ρ = log(a + b) / log((a + b)/2)` of the conjecture. -/
noncomputable def rho (a b : ℕ) : ℝ := Real.log (a + b) / Real.log ((a + b) / 2)

/-- The word whose first letter is `x` and whose runs have the given lengths. The letter after `x` is
`a + b - x`, the other letter of `{a, b}`. -/
def spell (a b : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, r :: l => List.replicate r x ++ spell a b (a + b - x) l

/-- The word `P_q(w)`: its run lengths are `a, w₁, …, wₙ, a`, in this order, and its last run has the
letter `q`. It is written from right to left, starting with the letter `q`. -/
def expand (a b q : ℕ) (w : List ℕ) : List ℕ := (spell a b q (a :: (w.reverse ++ [a]))).reverse

/-- Generation `k` of the tree: the words `P_{q_k} ⋯ P_{q_1}(ε)` with letters `q_1, …, q_k` in
`{a, b}`. -/
def level (a b : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => (level a b k).image (expand a b a) ∪ (level a b k).image (expand a b b)

/-- The words of the tree, of all generations. -/
def tree (a b : ℕ) : Set (List ℕ) := {w | ∃ k, w ∈ level a b k}

/-- The sum of `max(0, n - |w| - 1)` over all words `w` of the tree. The subtraction is that of the
natural numbers, so a negative difference counts as `0`. Only finitely many terms are not `0`; this is
part of the theorem `complexity_bounds`. -/
noncomputable def treeSum (a b n : ℕ) : ℕ := ∑ᶠ w ∈ tree a b, (n - w.length - 1)

/-- The sum of `(|w| + 2)^(-s)` over generation `k` of the tree. -/
noncomputable def powerSum (a b : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  ∑ w ∈ level a b k, ((w.length : ℝ) + 2) ^ (-s)

/-- The limit function `φ(s) = lim (1/k) log powerSum s k`. That the limit exists for `s ≥ 0` is the
theorem `tendsto_phi`. -/
noncomputable def phi (a b : ℕ) (s : ℝ) : ℝ :=
  limUnder atTop fun k : ℕ => Real.log (powerSum a b s k) / k

/-- The number `m = (a + b)/2`. -/
noncomputable def mean (a b : ℕ) : ℝ := (a + b) / 2

/-- The number `κ₀ = (b - a)² / (4 m (b + 1)²)`. -/
noncomputable def kappa (a b : ℕ) : ℝ := ((b : ℝ) - a) ^ 2 / (4 * mean a b * (b + 1) ^ 2)

/-- The number `θ = (m/2) (1 + √(1 - κ₀²))`. -/
noncomputable def theta (a b : ℕ) : ℝ := mean a b / 2 * (1 + √(1 - kappa a b ^ 2))

/-- The number `t = log 2 / log θ`. -/
noncomputable def lowerExponent (a b : ℕ) : ℝ := Real.log 2 / Real.log (theta a b)

/-- The constant `C = 1 / (4 (8 c m²)^t)` with `c = 2a/(m - 1)`. -/
noncomputable def lowerConstant (a b : ℕ) : ℝ :=
  1 / (4 * (8 * (2 * a / (mean a b - 1)) * mean a b ^ 2) ^ lowerExponent a b)

end OddSmoothWords
