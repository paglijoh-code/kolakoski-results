/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.SwitchRate
import KolakoskiCore.DensityBound

/-!
# Targets: Keane, Dekking, and the switch-route hypotheses

The two targets and the first two open hypotheses of the switch routes, as named `Prop`s.

* `Keane`: `S(N)/N → 0`, `S(N) = 2·#2 − N` over `K[1..N]`.
* `Dekking`: every smooth word is a factor of `K` (`L(K) = C∞`; the other inclusion is
  `DB.smooth_seg`, so `dekking_iff` gives the set equality).
* `PsiDiverges`: the hypothesis of Theorem B (`KeanePsi.lean`), `Ψ_r = Σ_{1≤d≤⌊r/4⌋} q_{r,d}/d → ∞`.
* `FlipRobustDiverges`: (3.5) of `results/measures/keane-criteria`: for some fixed `k ≥ 1`,
  `Σ_{1≤d≤⌊r/4⌋−k} F_{r,d,k} → ∞`.

Conventions are those of `Kseq.lean` and `SwitchRate.lean`. Cuts are numbered from `0`, so
`K[1..N]` is `pre N`; `k x = true` is the letter `2`. For the note's age `d ≥ 1` and terminal
row `r`, the masked type of a cut `x ∈ row (r − d)` is `keyK (d − 1) x`, its hidden phase is
`hb (d − 1) x`, and `N_r V_{r,d} = Ent d (r − d)`.
-/

namespace Kol.Tgt

open Kol Filter Topology List

/-! ### The targets -/

/-- `S(N) = 2·#{i ≤ N : K_i = 2} − N`. -/
def Sdisc (N : ℕ) : ℤ := 2 * ((pre N).count true : ℤ) - N

/-- **Keane's conjecture**: the density of `2`s in `K` is `1/2`, i.e. `S(N)/N → 0`. -/
def Keane : Prop := Tendsto (fun N : ℕ => (Sdisc N : ℝ) / N) atTop (𝓝 0)

/-- `w` occurs in `K` (cuts from `0`). -/
def IsFactor (w : List Bool) : Prop := ∃ s, seg s (s + w.length) = w

/-- **Dekking's conjecture** `L(K) = C∞`: every smooth word (`DB.Smooth`: no run of length `≥ 3`
in any iterated derivative, end runs of length `1` deleted) is a factor of `K`. -/
def Dekking : Prop := ∀ w, DB.Smooth w → IsFactor w

/-- With `DB.smooth_seg`, `Dekking` is the set equality `L(K) = C∞`. -/
theorem dekking_iff : Dekking ↔ {w | IsFactor w} = {w | DB.Smooth w} := by
  constructor
  · intro h; ext w; constructor
    · rintro ⟨s, hs⟩; rw [← hs]; exact DB.smooth_seg _ _
    · exact h w
  · intro h w hw
    have : w ∈ {w | DB.Smooth w} := hw
    rw [← h] at this; exact this

/-! ### Executable checks of the targets -/

/-- Bounded smoothness test: `j ≤ |w|` derivatives suffice for these guards. -/
def smoothB (w : List Bool) : Bool :=
  (List.range (w.length + 1)).all fun j => (DB.rl (DB.Dw^[j] w)).all (· ≤ 2)

/-- `w` occurs in the prefix `pre M`. -/
def factorB (M : ℕ) (w : List Bool) : Bool := decide (w <:+: pre M)

-- `K = 1 2 2 1 1 2 1 2 2 1 …`, and `S(N)` on the first cuts.
#guard (List.range 10).map Sdisc = [0, -1, 0, 1, 0, -1, 0, -1, 0, 1]
-- Dekking holds and is sharp for short words: a word of length ≤ 7 is smooth iff it occurs in
-- the first 2000 letters, and some words of each length ≥ 3 are not smooth.
#guard (List.range 8).all fun n => (allLists n).all fun w => smoothB w == factorB 300 w
#guard ((allLists 7).filter smoothB).length < 2 ^ 7

/-! ### Theorem B: `Ψ_r` -/

/-- The masked types at age `d` on terminal row `r`: `(d−1)`-keys of cuts of `I_{r−d}`. -/
def types (r d : ℕ) : Finset (List Bool) := (row (r - d)).image (keyK (d - 1))

/-- `N_r V_{r,d} = Σ_t c_t l_t x_t²`, as the sum of the squared-mean tile energies. -/
def NV (r d : ℕ) : ℚ := Ent d (r - d)

/-- `N_r S_{r,d} = Σ_t s_t l_t x_t²` (`s_t = sw`, the hidden-phase changes along the copies). -/
def NS (r d : ℕ) : ℚ := ∑ t ∈ types r d, (sw (r - d) (d - 1) t : ℚ) * (lw t * xt t ^ 2)

/-- `q_{r,d} = S_{r,d}/V_{r,d}`, `0` when `V = 0`. -/
def qrd (r d : ℕ) : ℚ := NS r d / NV r d

/-- `Ψ_r = Σ_{1≤d≤⌊r/4⌋} q_{r,d}/d` (Theorem B). -/
def Psi (r : ℕ) : ℚ := ∑ d ∈ Finset.Icc 1 (r / 4), qrd r d / d

/-- **The hypothesis of Theorem B**: `Ψ_r → ∞`. It implies Keane (`KeanePsi.lean`). -/
def PsiDiverges : Prop := Tendsto (fun r => (Psi r : ℝ)) atTop atTop

/-! ### keane-criteria, Theorem 12: `F_{r,d,k}` -/

/-- All consecutive returns `(x, y)` of one masked type among the cuts of `row s` (the edges of
the parent graph, switched or not). -/
def retEdges (s n : ℕ) : Finset (ℕ × ℕ) := (row s ×ˢ row s).filter fun e => IsNext s n e.1 e.2

/-- `σ_x = (−1)^{offset}`: the parity of the start of the `(d−1)`-tile of `x` inside the
preceding-row interval `[P^{d+k−1} z, …)` of its `(d+k)`-parent `z = parent k x`.
`true` means `−1`. -/
def sigma (d k x : ℕ) : Bool := (P^[d - 1] x - P^[d + k - 1] (parent k x)).bodd

/-- The cost of a parent sign assignment `g` (`g.getD (A − u(r−d−k))`, `true` = `−1`): the total
weight `w_i = l_t x_t²` of the edges with `g_A ≠ τ g_B`, `τ = σ_x σ_y`. -/
def flipCost (r d k : ℕ) (g : List Bool) : ℚ :=
  ∑ e ∈ retEdges (r - d) (d - 1),
    if (g.getD (parent k e.1 - u (r - d - k)) false ^^ g.getD (parent k e.2 - u (r - d - k)) false
        ^^ sigma d k e.1 ^^ sigma d k e.2) = true
    then lw (keyK (d - 1) e.1) * xt (keyK (d - 1) e.1) ^ 2 else 0

/-- The edges as data `(A, B, τ, w)` (a multiset: distinct edges may carry equal data). -/
def edgeData (r d k : ℕ) : Multiset (ℕ × ℕ × Bool × ℚ) :=
  (retEdges (r - d) (d - 1)).val.map fun e =>
    (parent k e.1 - u (r - d - k), parent k e.2 - u (r - d - k), sigma d k e.1 ^^ sigma d k e.2,
      lw (keyK (d - 1) e.1) * xt (keyK (d - 1) e.1) ^ 2)

/-- `flipCost` from the edge data. -/
def costOf (E : Multiset (ℕ × ℕ × Bool × ℚ)) (g : List Bool) : ℚ :=
  (E.map fun e => if (g.getD e.1 false ^^ g.getD e.2.1 false ^^ e.2.2.1) = true then e.2.2.2
    else 0).sum

theorem costOf_edgeData (r d k : ℕ) (g : List Bool) : costOf (edgeData r d k) g = flipCost r d k g
    := by
  simp only [costOf, edgeData, flipCost, Multiset.map_map, Function.comp_def,
    Finset.sum_eq_multiset_sum, Bool.xor_assoc]

/-- `W · F_{r,d,k}`: the minimum of `flipCost` over all signs on the parents `row (r−d−k)`
(computed through `costOf_edgeData`, the edge data built once). -/
def WF (r d k : ℕ) : ℚ :=
  let E := edgeData r d k
  (allLists (N (r - d - k))).foldl (fun a g => min a (costOf E g))
    (costOf E (List.replicate (N (r - d - k)) false))

/-- `F_{r,d,k} = min_g Σ_edges w_i 1{g_A ≠ τ g_B} / W`, `W = N_r V_d` (`0` when `W = 0`). -/
def Frdk (r d k : ℕ) : ℚ := WF r d k / NV r d

/-- **The hypothesis (3.5) of keane-criteria**: for some fixed `k ≥ 1`,
`Σ_{1≤d≤⌊r/4⌋−k} F_{r,d,k} → ∞`. Then `D_r → 0`, hence Keane. -/
def FlipRobustDiverges : Prop :=
  ∃ k ≥ 1, Tendsto (fun r => ((∑ d ∈ Finset.Icc 1 (r / 4 - k), Frdk r d k : ℚ) : ℝ)) atTop atTop

/-! ### Executable checks of `q` and `F` -/

-- Theorem 2's first inequality `F ≤ q` on small rows (all `d, k` with `d + k ≤ r ≤ 7`).
#guard (List.range 8).all fun r => (List.range r).all fun d => (List.range r).all fun k =>
  d = 0 || k = 0 || r < d + k || Frdk r d k ≤ qrd r d
-- `q ∈ [0, 1]`.
#guard (List.range 11).all fun r => (List.range r).all fun d =>
  d = 0 || (0 ≤ qrd r d && qrd r d ≤ 1)

end Kol.Tgt
