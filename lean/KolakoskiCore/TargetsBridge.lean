/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KolakoskiCore.TargetsWalk
import KolakoskiCore.KeanePsi
import KolakoskiCore.DekkingAnchor
import KolakoskiCore.DekkingChain

/-!
# Bridges from the targets to the local statements in `Kol.Dek` and `Kol.Keane`

The files of `Kol.Dek` and `Kol.Keane` state `Keane`, `Dekking`, `PsiDiverges` and `HarmDiv` locally.
They are the same statements:

* `keane_iff`: `Tgt.Keane ↔ Keane.KeaneProp` (`S(N) = d(K_1…K_N)`).
* `psiDiverges_iff`, `dekking_iff_B`, `harmDiv_iff`: definitional.
* `keane_of_psiDiverges : Tgt.PsiDiverges → Tgt.Keane` (Theorem B of `KeanePsi.lean`).
* `dekking_of_anchorUnbounded : Dek.AnchorUnbounded → Tgt.Dekking`.
-/

namespace Kol.Tgt

open Kol Filter Topology

theorem sdisc_eq (N : ℕ) : Sdisc N = d (seg 0 N) := by
  have h := List.count_true_add_count_false (pre N)
  rw [length_pre] at h
  unfold Sdisc d seg
  rw [List.drop_zero]
  have h' : ((pre N).count true : ℤ) + ((pre N).count false : ℤ) = N := by exact_mod_cast h
  linarith

theorem keane_iff : Keane ↔ Kol.Keane.KeaneProp := by
  have : (fun N : ℕ => (Sdisc N : ℝ) / N) = fun n : ℕ => (d (seg 0 n) : ℝ) / n :=
    funext fun N => by rw [sdisc_eq]
  unfold Keane Kol.Keane.KeaneProp
  rw [this]

theorem psiDiverges_iff : PsiDiverges ↔ Kol.Keane.PsiDiverges := Iff.rfl

theorem dekking_iff_B : Dekking ↔ Kol.Dek.DekkingB := Iff.rfl

theorem harmDiv_iff (E : Set ℕ) : HarmDiv E ↔ Kol.Dek.HarmDiv E := Iff.rfl

/-- **Theorem B** of `KeanePsi.lean`: `Ψ_r → ∞ ⇒ Keane`. -/
theorem keane_of_psiDiverges (h : PsiDiverges) : Keane :=
  keane_iff.2 (Kol.Keane.keane_of_psi h)

/-- The anchor `(2,1^h,0)` for unbounded `h` gives Dekking. -/
theorem dekking_of_anchorUnbounded (h : Kol.Dek.AnchorUnbounded) : Dekking :=
  Kol.Dek.dekking_of_anchor h

end Kol.Tgt
