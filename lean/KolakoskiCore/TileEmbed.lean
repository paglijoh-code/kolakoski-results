/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.DekkingAnchor
import KolakoskiCore.TargetsCore
import KolakoskiCore.OMThm

/-!
# The tile-embedding lemma

* `tile_embedding`: every smooth word is a factor of a tile word `W_h(c; b₁…b_h)`, with any
  prescribed margin on both sides. omission-markers NOTE.md §0 quotes this lemma without proof.
* `misses_of_omitted`: if K omits a smooth word, then K misses a typed key of some depth.
* `not_dekking_markers`, `not_dekking_lock`: the abstract of omission-markers, under the hypothesis
  that Dekking's conjecture fails.
-/

namespace Kol
namespace OM

open List TT DB MeasureTheory
open FC (Yh)
open Kol.Dek (smooth_infix_E)
open Kol.Tgt (Dekking IsFactor)

/-- The tiles `W(2; 1,…,1)` start with `12` and are arbitrarily long. -/
lemma long_tile (n : ℕ) : ∃ l, W true (replicate (n + 2) false) = false :: true :: l ∧
    n ≤ l.length := by
  induction n with
  | zero => exact ⟨[], by decide, by simp⟩
  | succ n ih =>
    obtain ⟨l, hl, hn⟩ := ih
    refine ⟨true :: E false l, ?_, ?_⟩
    · rw [replicate_succ', W, Wf_snoc, ← W, hl]; simp [E, val]
    · have := length_le_valsum l
      rw [length_cons, length_E]; omega

/-- **Tile-embedding lemma.** Every smooth word is a factor of a tile word, with margin at least
`r` on both sides. -/
theorem tile_embedding : ∀ (w : List Bool), Smooth w → ∀ r : ℕ, ∃ c ts A B,
    W c ts = A ++ w ++ B ∧ r ≤ A.length ∧ r ≤ B.length := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  intro hw r
  by_cases hne : w = []
  · subst hne
    obtain ⟨l, hl, h⟩ := long_tile (2 * r)
    refine ⟨true, _, l.take r |>.cons true |>.cons false, l.drop r, by rw [hl]; simp, ?_, ?_⟩
    · simp; omega
    · simp; omega
  obtain ⟨hlt, γ, hγ⟩ := smooth_infix_E hw hne
  obtain ⟨c, ts, A, B, h, hA, hB⟩ := ih _ (hn ▸ hlt) (Dw w) rfl (smooth_Dw hw) (r + 1)
  obtain ⟨A', x, rfl⟩ := A.eq_nil_or_concat'.resolve_left (by rintro rfl; simp at hA)
  obtain ⟨y, B', rfl⟩ := exists_cons_of_ne_nil (l := B) (by rintro rfl; simp at hB)
  obtain ⟨p, q, hpq⟩ := hγ x y
  refine ⟨c, ts ++ [γ ^^ A'.length.bodd], E (γ ^^ A'.length.bodd) A' ++ p,
    q ++ E (γ ^^ (x :: Dw w ++ [y]).length.bodd) B', ?_, ?_, ?_⟩
  · have e : A' ++ [x] ++ Dw w ++ y :: B' = A' ++ ((x :: Dw w ++ [y]) ++ B') := by simp
    rw [W, Wf_snoc, ← W, h, e, E_append, E_append, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
      ← hpq]
    simp only [append_assoc]
  · have := length_le_valsum A'
    simp only [length_append, length_E, length_singleton] at hA ⊢; omega
  · have := length_le_valsum B'
    simp only [length_append, length_E, length_cons] at hB ⊢; omega

/-- If K omits a smooth word, then K misses a typed key of some depth. -/
theorem misses_of_omitted {w : List Bool} (hw : Smooth w)
    (ho : ¬ ∃ a, seg a (a + w.length) = w) : ∃ h y, Misses h y := by
  obtain ⟨c, ts, A, B, h, -, -⟩ := tile_embedding w hw 0
  refine ⟨ts.length, c :: ts, by simp, fun i hi => ho ⟨P^[ts.length] i + A.length, ?_⟩⟩
  have e := Wty_keyK ts.length i
  rw [hi, Wty, h] at e
  have hl := congrArg List.length e
  simp only [length_append, length_seg] at hl
  rw [← PL.seg_take (b := P^[ts.length] (i + 1)) (by
      have := P_iter_mono ts.length (Nat.le_succ i); simp only [Nat.succ_eq_add_one] at this; omega),
    ← PL.seg_drop, ← e, append_assoc, drop_left, take_left]

/-- **The abstract of omission-markers.** If Dekking's conjecture fails, then for every ergodic
invariant law on the hull, its support or that of its derivative has a parity marker; and every
minimal subsystem or its derivative has a continuous lock. -/
theorem not_dekking_markers (hD : ¬ Dekking) :
    (∀ ξ, ErgLaw ξ → (∃ w, Marker ξ.support w) ∨ ∃ w, Marker (Palm ξ).support w) ∧
    (∀ ξ, ErgLaw ξ → ∀ j, MarkerLock (Palm^[j] ξ) ∨ MarkerLock (Palm^[j + 1] ξ)) ∧
    ∀ A ⊆ Yh, MinSub A → ContLock A ∨ ContLock (DA A) := by
  obtain ⟨w, hw, ho⟩ : ∃ w, Smooth w ∧ ¬ IsFactor w := by simpa [Dekking] using hD
  obtain ⟨h, y, hy⟩ := misses_of_omitted hw fun ⟨a, ha⟩ => ho ⟨a, ha⟩
  exact ⟨fun ξ => thmC_a hy, fun ξ => thmC_b hy, fun A => thmC_c hy⟩

/-- If Dekking's conjecture fails and the hull has a unique minimal subsystem, then K has a parity
lock of finite length. -/
theorem not_dekking_lock (hD : ¬ Dekking) {A : Set (ℤ → Bool)} (hAY : A ⊆ Yh) (hA : MinSub A)
    (hU : ∀ A' ⊆ Yh, MinSub A' → A' = A) : CondII := by
  obtain ⟨w, hw, ho⟩ : ∃ w, Smooth w ∧ ¬ IsFactor w := by simpa [Dekking] using hD
  obtain ⟨h, y, hy⟩ := misses_of_omitted hw fun ⟨a, ha⟩ => ho ⟨a, ha⟩
  exact cor41 hy hAY hA hU

end OM
end Kol
