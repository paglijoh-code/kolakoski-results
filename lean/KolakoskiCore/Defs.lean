import Mathlib

/-!
# Run expansion: definitions

Conventions:

* A letter is a `Bool`: `false` is the letter 1, `true` is the letter 2 (`val`).
* A phase bit is a `Bool`: phase `false` (0) starts with a run of ones, phase `true` (1) with a run
  of twos. So a phase bit is the colour of the first run, encoded like a letter.
* `E b w` is the run expansion of `w` with phase `b`: runs of lengths `w₁, w₂, …`, colours
  alternating, the first run of colour `1 + b`.
* A depth-`n` type is `y = (c; t₁, …, tₙ)`; `W c ts` is `W_n(y)` with `W₀ = c`,
  `W_i = E_{t_i}(W_{i-1})`. So `L_i = |W_i|` uses `c, t₁ … t_{i-1}` and `d_i` uses one more symbol.
* `B c ts` is the phase list of the next-cut type: `t_j ↦ t_j XOR (L_{j-1}(y) mod 2)`, seed fixed.
  (`L₀ = 1`, so `t₁` is always flipped.)
* `J ts` complements every phase bit, seed fixed.
* As in the notes, a type is also a single binary string
  `c :: ts` whose first digit is a letter: `1y = false :: y`, `2y = true :: y`.
-/

namespace Kol

/-- Numerical value of a letter: `false ↦ 1`, `true ↦ 2`. -/
def val (x : Bool) : ℕ := if x then 2 else 1

/-- Run expansion with phase `b` (first run has colour `b`, i.e. the letter `1 + b`). -/
def E (b : Bool) : List Bool → List Bool
  | [] => []
  | x :: w => List.replicate (val x) b ++ E (!b) w

/-- Iterated run expansion of an arbitrary word `w` along a list of phases. -/
def Wf (w : List Bool) : List Bool → List Bool
  | [] => w
  | t :: ts => Wf (E t w) ts

/-- `W c ts = W_n(c; t₁,…,tₙ)` with `n = ts.length`. -/
def W (c : Bool) (ts : List Bool) : List Bool := Wf [c] ts

/-- Discrepancy `d(w) = #₂ w − #₁ w`. -/
def d (w : List Bool) : ℤ := (w.count true : ℤ) - (w.count false : ℤ)

/-- Next-cut phase map started from an arbitrary word `w` (`w` plays the role of `W_{j-1}`). -/
def Bf (w : List Bool) : List Bool → List Bool
  | [] => []
  | t :: ts => (t ^^ w.length.bodd) :: Bf (E t w) ts

/-- Inverse of `Bf w` (solves for the old bit, then expands with it). -/
def Binvf (w : List Bool) : List Bool → List Bool
  | [] => []
  | t' :: ts => (t' ^^ w.length.bodd) :: Binvf (E (t' ^^ w.length.bodd) w) ts

/-- `B` on the phases of a type with seed `c`: `t_j ↦ t_j XOR (L_{j-1} mod 2)`. -/
def B (c : Bool) (ts : List Bool) : List Bool := Bf [c] ts

/-- Inverse of `B c`. -/
def Binv (c : Bool) (ts : List Bool) : List Bool := Binvf [c] ts

/-- `J`: complement every phase bit (the seed is not part of `ts`). -/
def J (ts : List Bool) : List Bool := ts.map (!·)

/-- `B` on types written as one string `c :: ts` (seed first). -/
def Bty : List Bool → List Bool
  | [] => []
  | c :: ts => c :: B c ts

/-- Inverse of `Bty`. -/
def Btyinv : List Bool → List Bool
  | [] => []
  | c :: ts => c :: Binv c ts

/-- Constituents of a type `z = s :: y` in the first split (eq. (5)):
`1y` has the one constituent `y`, `2y` has the two constituents `y, By`. Depth-0 types have none. -/
def constituents : List Bool → List (List Bool)
  | false :: y@(_ :: _) => [y]
  | true :: y@(_ :: _) => [y, Bty y]
  | _ => []

/-- All binary strings of length `n`. A depth-`n` type is a string of length `n + 1`. -/
def allLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allLists n).map (false :: ·) ++ (allLists n).map (true :: ·)

/-- `ε = +1` for a first run of twos (phase `true`), `−1` otherwise. -/
def eps (b : Bool) : ℤ := if b then 1 else -1

/-- `H(w) = Σ_{a : w_a = 1} (-1)^{#{b < a : w_b = 2}}` (0-indexed positions). -/
def H (w : List Bool) : ℤ :=
  ((List.range w.length).map
    (fun a => if w[a]? = some false then (-1 : ℤ) ^ ((w.take a).count true) else 0)).sum

/-- Indicator of an odd natural number, as an integer. -/
def oddInd (n : ℕ) : ℤ := if n.bodd then 1 else 0

end Kol
