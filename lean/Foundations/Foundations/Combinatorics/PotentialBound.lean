/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

/-!
# Potential bounds for weighted deterministic automata

A deterministic automaton reads letters `x : α`, moving from state `s` to `next s x` and earning
`g s x`. A *potential* `π` with `π s + g s x ≤ π (next s x)` on an invariant set of states bounds
the total gain of every input word by the change of potential. This is the certificate form of the
statement that no cycle has positive total gain (the dual of the maximum mean cycle problem).

## Main results

* `PotentialBound.gainSum_add_le`: `gainSum s w + π s ≤ π (w.foldl next s)`.
* `PotentialBound.gainSum_le`: if `π` takes values in `[m, M]` on the invariant set, every input
  word gains at most `M − m`.
-/

@[expose] public section

namespace PotentialBound

variable {S α : Type*} {G : Type*} [AddCommGroup G]

/-- Total gain of reading `w` from state `s`. -/
def gainSum (next : S → α → S) (g : S → α → G) : S → List α → G
  | _, [] => 0
  | s, x :: w => g s x + gainSum next g (next s x) w

@[simp] lemma gainSum_nil (next : S → α → S) (g : S → α → G) (s : S) : gainSum next g s [] = 0 :=
  rfl

lemma gainSum_cons (next : S → α → S) (g : S → α → G) (s : S) (x : α) (w : List α) :
    gainSum next g s (x :: w) = g s x + gainSum next g (next s x) w := rfl

variable [LinearOrder G] [IsOrderedAddMonoid G]

/-- An invariant set stays invariant along any input word. -/
lemma foldl_mem (next : S → α → S) (I : S → Prop) (hI : ∀ s x, I s → I (next s x)) :
    ∀ (w : List α) {s : S}, I s → I (w.foldl next s)
  | [], _, hs => hs
  | x :: w, s, hs => foldl_mem next I hI w (hI s x hs)

/-- The potential inequality, summed along the input. -/
theorem gainSum_add_le (next : S → α → S) (g : S → α → G) (π : S → G) (I : S → Prop)
    (hI : ∀ s x, I s → I (next s x)) (h : ∀ s x, I s → π s + g s x ≤ π (next s x)) :
    ∀ (w : List α) (s : S), I s → gainSum next g s w + π s ≤ π (w.foldl next s)
  | [], s, _ => by simp
  | x :: w, s, hs => by
    have ih := gainSum_add_le next g π I hI h w (next s x) (hI s x hs)
    have := h s x hs
    rw [gainSum_cons, List.foldl_cons]
    calc g s x + gainSum next g (next s x) w + π s
        = gainSum next g (next s x) w + (π s + g s x) := by abel
      _ ≤ gainSum next g (next s x) w + π (next s x) := by gcongr
      _ ≤ _ := ih

/-- **Potential bound.** If `π` is a potential with values in `[m, M]` on an invariant set, every
input word read from that set gains at most `M − m`. -/
theorem gainSum_le (next : S → α → S) (g : S → α → G) (π : S → G) (I : S → Prop)
    (hI : ∀ s x, I s → I (next s x)) (h : ∀ s x, I s → π s + g s x ≤ π (next s x))
    {m M : G} (hm : ∀ s, I s → m ≤ π s) (hM : ∀ s, I s → π s ≤ M) (w : List α) {s : S}
    (hs : I s) : gainSum next g s w ≤ M - m := by
  have h1 := gainSum_add_le next g π I hI h w s hs
  have hfin := foldl_mem next I hI w hs
  have h2 := hM _ hfin
  have h3 := hm s hs
  rw [le_sub_iff_add_le]
  calc gainSum next g s w + m ≤ gainSum next g s w + π s := by gcongr
    _ ≤ _ := h1.trans h2

end PotentialBound
