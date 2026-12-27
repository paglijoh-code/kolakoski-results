/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.OMHull
import KolakoskiCore.TileThmCor

/-!
# Two-sided run expansion

The derivative `Dz` of a two-sided sequence (read from the run starting at `0`) has a right
inverse: for `y : ℤ → Bool` and a colour `c`, `exists_lift` gives `x` with a run of colour `c`
starting at `0`, all runs of length at most `2`, and `Dz x = y`. If `y` is smooth, so is `x`.

`exists_smooth_letter`: there is a two-sided smooth sequence with a given letter at `0`.
-/

namespace Kol
namespace LZ

open List TT Set
open OM (exists_rs_eq)

/-- Cut points: `P 0 = 0` and `P (k+1) = P k + y_k` (letters as numbers `1`, `2`). -/
lemma exists_cuts (y : ℤ → Bool) :
    ∃ P : ℤ → ℤ, P 0 = 0 ∧ ∀ k, P (k + 1) = P k + val (y k) := by
  refine ⟨fun k => if 0 ≤ k then ∑ i ∈ Finset.range k.toNat, (val (y i) : ℤ)
    else - ∑ i ∈ Finset.range (-k).toNat, (val (y (-(i : ℤ) - 1)) : ℤ), by simp, fun k => ?_⟩
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    have h1 : (0 : ℤ) ≤ k + 1 := by omega
    have h2 : (0 : ℤ) ≤ k := by omega
    simp only [h1, h2, ↓reduceIte]
    rw [show ((k : ℤ) + 1).toNat = k + 1 by omega, Finset.sum_range_succ]; simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    have h2 : ¬ (0 : ℤ) ≤ -(m : ℤ) - 1 := by omega
    simp only [h2, ↓reduceIte]
    rw [show (-(-(m : ℤ) - 1)).toNat = m + 1 by omega, Finset.sum_range_succ]
    split_ifs with h
    · have : m = 0 := by omega
      subst this; simp
    · rw [show (-(-(m : ℤ) - 1 + 1)).toNat = m by omega]; ring

lemma val_cases (b : Bool) : (val b : ℤ) = 1 ∨ (val b : ℤ) = 2 := by cases b <;> simp [val]

/-- **Two-sided run expansion.** -/
theorem exists_lift (c : Bool) (y : ℤ → Bool) :
    ∃ x : ℤ → Bool, NoTri x ∧ IsRS x 0 ∧ x 0 = c ∧ Dz x = y := by
  obtain ⟨P, P0, hP⟩ := exists_cuts y
  have hmono : StrictMono P := strictMono_int_of_lt_succ fun k => by
    rw [hP]; rcases val_cases (y k) with h | h <;> omega
  have hidx : ∀ z, ∃ k, P k ≤ z ∧ z < P (k + 1) := by
    intro z
    induction z using Int.induction_on with
    | zero => exact ⟨0, P0.le, by rw [hP, P0]; rcases val_cases (y 0) with h | h <;> omega⟩
    | succ z ih =>
      obtain ⟨k, h1, h2⟩ := ih
      rcases lt_or_ge ((z : ℤ) + 1) (P (k + 1)) with h | h
      · exact ⟨k, by omega, h⟩
      · exact ⟨k + 1, h, by
          have := hP (k + 1); rcases val_cases (y (k + 1)) with h | h <;> omega⟩
    | pred z ih =>
      obtain ⟨k, h1, h2⟩ := ih
      rcases le_or_gt (P k) (-(z : ℤ) - 1) with h | h
      · exact ⟨k, h, by omega⟩
      · refine ⟨k - 1, ?_, by rw [sub_add_cancel]; omega⟩
        have := hP (k - 1); rw [sub_add_cancel] at this
        rcases val_cases (y (k - 1)) with h | h <;> omega
  choose I hI1 hI2 using hidx
  have uniq : ∀ z k, P k ≤ z → z < P (k + 1) → I z = k := by
    intro z k h1 h2
    have a := hmono.lt_iff_lt.mp (h1.trans_lt (hI2 z))
    have b := hmono.lt_iff_lt.mp ((hI1 z).trans_lt h2)
    omega
  have hIP : ∀ k, I (P k) = k := fun k => uniq _ _ le_rfl (hmono (by omega))
  set x : ℤ → Bool := fun z => c ^^ (I z).bodd with hx
  have hsucc : ∀ z, I (z + 1) = I z ∨ I (z + 1) = I z + 1 := by
    intro z
    rcases lt_or_ge (z + 1) (P (I z + 1)) with h | h
    · exact Or.inl (uniq _ _ ((hI1 z).trans (by omega)) h)
    · refine Or.inr (uniq _ _ h ?_)
      have := hP (I z + 1); have := hI2 z
      rcases val_cases (y (I z + 1)) with h | h <;> omega
  have hsame : ∀ z, x z = x (z + 1) → I (z + 1) = I z := by
    intro z h
    rcases hsucc z with h1 | h1
    · exact h1
    · exfalso; simp only [hx, h1, Int.bodd_add] at h
      revert h; cases c <;> cases (I z).bodd <;> simp
  have hN : NoTri x := by
    rintro z ⟨h1, h2⟩
    have a := hsame z h1
    have b := hsame (z + 1) (by rw [h2]; congr 1; ring)
    have e1 := hI1 z
    have e2 := hI2 (z + 1 + 1)
    rw [b, a, hP] at e2
    rcases val_cases (y (I z)) with h | h <;> omega
  have hI0 : I 0 = 0 := by have := hIP 0; rwa [P0] at this
  have h0 : IsRS x 0 := by
    intro h
    have := hsame (0 - 1) (by rw [h]; rfl)
    rw [sub_add_cancel, hI0] at this
    have := hI2 (0 - 1); rw [← ‹0 = I (0 - 1)›, hP, P0] at this
    have := hI1 (0 - 1); rw [← ‹0 = I (0 - 1)›, P0] at this
    omega
  have hD : ∀ k, x (P k) = x (P k + 1) ↔ y k = true := by
    intro k
    constructor
    · intro h
      have := hsame _ h; rw [hIP] at this
      have h2 := hI2 (P k + 1); rw [this, hP] at h2
      cases hy : y k
      · rw [hy] at h2; simp [val] at h2
      · rfl
    · intro h
      have : I (P k + 1) = k := uniq _ _ (by omega) (by rw [hP, h]; simp [val])
      simp only [hx, this, hIP]
  have hnxt : ∀ k, nxt x (P k) = P (k + 1) := by
    intro k
    rw [nxt, hP]
    by_cases h : x (P k) = x (P k + 1)
    · rw [ite_eq_left h, (hD k).mp h]; simp [val]
    · rw [ite_eq_right h]
      have : y k = false := by simpa using fun h' => h ((hD k).mpr h')
      rw [this]; simp [val]
  have hrs : ∀ k, rs x k = P k := by
    intro k
    induction k using Int.induction_on with
    | zero => simp [P0]
    | succ k ih => rw [rs_succ hN h0, ih, hnxt]
    | pred k ih =>
      have e : nxt x (P (-(k : ℤ) - 1)) = P (-k) := by rw [hnxt, sub_add_cancel]
      have hp : IsRS x (P (-(k : ℤ) - 1)) := by
        intro h
        have := hsame (P (-(k : ℤ) - 1) - 1) (by rw [h, sub_add_cancel])
        rw [sub_add_cancel, hIP] at this
        have := hI1 (P (-(k : ℤ) - 1) - 1)
        rename_i q
        rw [← q] at this; omega
      rw [rs_pred hN h0, ih, ← e, prv_nxt hp]
  refine ⟨x, hN, h0, by simp [hx, hI0], ?_⟩
  funext k
  rw [Dz, hrs]
  cases hy : y k
  · simpa using fun h => by rw [(hD k).mp h] at hy; cases hy
  · simpa using (hD k).mpr hy

/-- If the derivative is smooth, so is the sequence. -/
theorem mem_Xs_of_Dz {x : ℤ → Bool} (hN : NoTri x) (h0 : IsRS x 0) (h : Dz x ∈ Xs) : x ∈ Xs := by
  intro a n
  -- a run start `rs x j ≤ a`
  obtain ⟨j, hj⟩ : ∃ j, rs x j ≤ a := by
    refine ⟨-(a.natAbs : ℤ), ?_⟩
    have : ∀ m : ℕ, rs x (-(m : ℤ)) ≤ -m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have := rs_lt_succ hN h0 (-((m + 1 : ℕ) : ℤ))
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at this
        push_cast at *; omega
    have := this a.natAbs; omega
  set x' := zsh (rs x j) x with hx'
  have hN' : NoTri x' := hN.zsh _
  have h0' : IsRS x' 0 := isRS_zsh.mpr (by simpa using isRS_rs hN h0 j)
  have hD' : Dz x' = zsh j (Dz x) := Dz_shift hN h0 j
  have hge : ∀ m : ℕ, (m : ℤ) ≤ rs x' m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => have := rs_lt_succ hN' h0' m; push_cast; omega
  set N := (a - rs x j).toNat + n
  have hs : DB.Smooth (wd x' 0 (rs x' N).toNat) := by
    rw [wd_rs hN' h0', hD']
    exact DB.smooth_E (zsh_mem_Xs h j 0 N) _
  refine DB.smooth_infix ?_ hs
  have hN2 := hge N
  obtain ⟨r, hr⟩ : ∃ r, (rs x' N).toNat = (a - rs x j).toNat + n + r :=
    ⟨(rs x' N).toNat - N, by omega⟩
  rw [hr, wd_add, wd_add]
  refine ⟨wd x' 0 (a - rs x j).toNat, wd x' (0 + ((a - rs x j).toNat + n : ℕ)) r, ?_⟩
  congr 2
  rw [hx', wd_zsh]; congr 1; omega

/-- There is a two-sided smooth sequence with letter `a` at `0`. -/
theorem exists_smooth_letter (a : Bool) : ∃ x ∈ Xs, x 0 = a := by
  obtain ⟨μ, hμ⟩ : ∃ μ, μ ∈ MX := by
    obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (Filter.map
      (fun N => (MeasureTheory.empiricalMeasure SymbolicDynamics.OneSided.shift kx
        N).toProbabilityMeasure) Filter.atTop)
    obtain ⟨μ, h, -⟩ := natExt_mem_MX hν
    exact ⟨μ, h⟩
  have := hμ.1
  have hne : (Xs : Set (ℤ → Bool)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hμ.2.2
    rw [h, compl_empty, MeasureTheory.measure_univ] at this
    exact one_ne_zero this
  obtain ⟨x, hx⟩ := hne
  have hN := noTri_of_mem_Xs hx
  by_contra hcon
  push Not at hcon
  have hall : ∀ z, x z ≠ a := fun z h => hcon _ (zsh_mem_Xs hx z) (by simpa using h)
  refine hN 0 ⟨?_, ?_⟩ <;>
  · have h1 := hall 0; have h2 := hall (0 + 1); have h3 := hall (0 + 2)
    revert h1 h2 h3
    cases x 0 <;> cases x (0 + 1) <;> cases x (0 + 2) <;> cases a <;> simp

/-- **Smooth lift.** For a smooth `y` and a colour `c` there is a smooth `x` with a run of colour
`c` starting at `0` and derivative `y`. -/
theorem exists_smooth_lift (c : Bool) {y : ℤ → Bool} (hy : y ∈ Xs) :
    ∃ x ∈ Xs, IsRS x 0 ∧ x 0 = c ∧ Dz x = y := by
  obtain ⟨x, h1, h2, h3, h4⟩ := exists_lift c y
  exact ⟨x, mem_Xs_of_Dz h1 h2 (h4 ▸ hy), h2, h3, h4⟩

end LZ
end Kol
