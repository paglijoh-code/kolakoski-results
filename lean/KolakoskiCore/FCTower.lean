/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FCThmB
import KolakoskiCore.ParityLock

/-!
# Finite changes: towers of run-length words

Theorem B of `structure/finite-changes` holds for factors of K and also for factors of words in
the two-sided smooth shift X. The proof only uses that each occurrence sits in a tower of
run-length words of bounded depth. This file sets up such towers, one-sided and of finite depth.

A `Tower N` is a family of one-sided words `w n : ℕ → Bool` and run starts `Q n : ℕ → ℕ` such
that, for `n < N`, `w n` is the run expansion of `w (n + 1)`: run `a` of `w n` starts at `Q n a`,
has length `val (w (n + 1) a)`, and has letter `xor (w n 0) a.bodd` (the colours alternate).

K is a tower of every depth (`kTower`), with `w n = k` and `Q n = P`.
-/

namespace Kol
namespace FC

/-- The factor `w[a, b)` of a one-sided word. -/
def wseg (w : ℕ → Bool) (a b : ℕ) : List Bool := (List.range (b - a)).map fun i => w (a + i)

/-- A tower of run-length words of depth `N`. -/
structure Tower (N : ℕ) where
  /-- The word at height `n`. -/
  w : ℕ → ℕ → Bool
  /-- The start of run `a` of `w n`. -/
  Q : ℕ → ℕ → ℕ
  zero : ∀ n < N, Q n 0 = 0
  succ : ∀ n < N, ∀ a, Q n (a + 1) = Q n a + val (w (n + 1) a)
  run : ∀ n < N, ∀ a i, i < val (w (n + 1) a) → w n (Q n a + i) = xor (w n 0) a.bodd

/-- K is a tower of every depth. -/
def kTower (N : ℕ) : Tower N where
  w _ := k
  Q _ := P
  zero _ _ := P_zero
  succ _ _ a := P_succ a
  run _ _ a i hi := by rw [k_zero, Bool.false_xor]; exact PL.k_run hi

lemma wseg_k (a b : ℕ) : wseg k a b = seg a b := by
  rcases le_or_gt b a with h | h
  · simp [wseg, seg, Nat.sub_eq_zero_of_le h, length_pre, h]
  · obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le h.le
    apply List.ext_getElem?
    intro i
    rcases lt_or_ge i L with hi | hi
    · rw [RO.seg_get a L i hi]; simp [wseg, hi]
    · rw [List.getElem?_eq_none (by simp [wseg]; omega),
        List.getElem?_eq_none (by simp [seg, length_pre]; omega)]

end FC
end Kol
