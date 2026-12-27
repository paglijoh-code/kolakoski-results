/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGKey
import KolakoskiCore.SingleAge
import KolakoskiCore.DensityBound

/-!
# The Kolakoski word as a two-sided word, and its row laws (`four-guess-dichotomy`, §1)

`Kz z = K_{|z|+1}` is a smooth two-sided word with a run start at the origin and `Dz Kz = Kz`. So
the derivative read at the site `s` is `Kz` read at the index of the run of `s`, and the typed
`n`-key at the site `s` of `Kz` is `keyK n a` for the cut `a` with `Pⁿ(a) ≤ s < Pⁿ(a+1)`.

* `Kz_mem_Xs`, `Dz_Kz`, `rs_Kz_nat`; `kz_Kz`: the key at a site;
* the row laws `rho r` and `Palm_rho` are in `FGLim`.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory
open OM (cpl)

/-- `K`, reflected at its first letter. -/
def Kz (z : ℤ) : Bool := k z.natAbs

lemma Kz_nat (n : ℕ) : Kz n = k n := rfl

lemma Kz_neg (n : ℕ) : Kz (-(n : ℤ)) = k n := by simp [Kz]

lemma Kz_of_nonneg {z : ℤ} (hz : 0 ≤ z) : Kz z = k z.toNat := by rw [Kz]; congr 1; omega
lemma Kz_of_nonpos {z : ℤ} (hz : z ≤ 0) : Kz z = k (-z).toNat := by rw [Kz]; congr 1; omega

/-- Two consecutive letters at the start of a run. -/
lemma k_eq_iff (j : ℕ) : k (P j) = k (P j + 1) ↔ k j = true := by
  cases h : k j
  · have : P j + 1 = P (j + 1) := by rw [P_succ, h]; rfl
    rw [this, k_P, k_P]; simp
  · rw [k_P, k_P_succ h]; simp

/-- The last letter of a run differs from the first letter of the next one. -/
lemma k_last_ne (j : ℕ) : k (P (j + 1) - 1) ≠ k (P (j + 1)) := by
  have : k (P (j + 1) - 1) = j.bodd := by
    rw [P_succ]
    cases h : k j
    · simpa using k_P j
    · simpa using k_P_succ h
  rw [this, k_P]; simp

lemma no_three (n : ℕ) : ¬ (k n = k (n + 1) ∧ k (n + 1) = k (n + 2)) := by
  rintro ⟨h1, h2⟩
  have h := DB.smooth_seg n (n + 3) 0 3
  have e : seg n (n + 3) = List.replicate 3 (k n) := by
    rw [seg_cons (by omega), seg_cons (by omega), show n + 3 = n + 1 + 1 + 1 by ring, seg_single]
    simp [List.replicate, ← h2, ← h1]
  rw [Function.iterate_zero, id, e] at h
  have := h (by cases k n <;> decide)
  omega

lemma noTri_Kz : NoTri Kz := by
  intro z
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact no_three n
  · rcases eq_or_ne z (-1) with rfl | h
    · rintro ⟨h1, -⟩
      exact absurd h1 (by decide)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z - 2 by omega)
      rintro ⟨h1, h2⟩
      refine no_three n ?_
      rw [Kz_of_nonpos (by omega), Kz_of_nonpos (by omega)] at h1 h2
      rw [show (-z).toNat = n + 2 by omega, show (-(z + 1)).toNat = n + 1 by omega] at h1
      rw [show (-(z + 1)).toNat = n + 1 by omega, show (-(z + 2)).toNat = n by omega] at h2
      exact ⟨h2.symm, h1.symm⟩

lemma isRS_Kz : IsRS Kz 0 := by unfold IsRS; decide

lemma rs_Dz_nat (j : ℕ) : rs Kz j = P j ∧ Dz Kz j = k j := by
  have hD : ∀ j : ℕ, rs Kz j = P j → Dz Kz j = k j := fun j h => by
    rw [Dz, h, show ((P j : ℕ) : ℤ) + 1 = ((P j + 1 : ℕ) : ℤ) by push_cast; rfl, Kz_nat, Kz_nat]
    have := k_eq_iff j
    cases hk : k j <;> simp [this, hk]
  induction j with
  | zero => exact ⟨by simp [P_zero], hD 0 (by simp [P_zero])⟩
  | succ j ih =>
    have : rs Kz ((j + 1 : ℕ) : ℤ) = P (j + 1) := by
      push_cast
      rw [rs_succ_eq noTri_Kz isRS_Kz, ih.1, ih.2, P_succ]; push_cast; rfl
    exact ⟨this, hD _ this⟩

lemma rs_Kz_neg (j : ℕ) : rs Kz (-(j : ℤ)) = 1 - P (j + 1) := by
  induction j with
  | zero => simp; decide
  | succ j ih =>
    rw [show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 by push_cast; ring, rs_pred noTri_Kz isRS_Kz, ih,
      prv, P_succ (j + 1)]
    have h1 : 1 ≤ P (j + 1) := (by omega : 1 ≤ j + 1).trans (le_P _)
    have e1 : Kz (1 - (P (j + 1) : ℤ) - 2) = k (P (j + 1) + 1) := by
      rw [Kz_of_nonpos (by omega)]; congr 1; omega
    have e2 : Kz (1 - (P (j + 1) : ℤ) - 1) = k (P (j + 1)) := by
      rw [Kz_of_nonpos (by omega)]; congr 1; omega
    rw [e1, e2]
    have := k_eq_iff (j + 1)
    cases hk : k (j + 1)
    · rw [ite_eq_right (fun h => by simp [this.mp h.symm] at hk)]; simp
    · rw [ite_eq_left (this.mpr hk).symm]; simp; ring

/-- `K` is its own derivative on both sides. -/
theorem Dz_Kz : Dz Kz = Kz := by
  funext z
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    exact (rs_Dz_nat n).2
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -z - 1 by omega)
    obtain rfl : z = -((n + 1 : ℕ) : ℤ) := by push_cast; omega
    have h := rs_succ_eq noTri_Kz isRS_Kz (-((n + 1 : ℕ) : ℤ))
    rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, rs_Kz_neg, rs_Kz_neg,
      P_succ (n + 1)] at h
    rw [Kz_neg]
    push_cast at h
    have h2 : (val (k (n + 1)) : ℤ) = val (Dz Kz (-((n + 1 : ℕ) : ℤ))) := by push_cast; linarith
    revert h2
    cases k (n + 1) <;> cases Dz Kz (-((n + 1 : ℕ) : ℤ)) <;> simp

lemma wd_infix (x : ℤ → Bool) {a b : ℤ} {n m : ℕ} (h1 : b ≤ a) (h2 : a + n ≤ b + m) :
    wd x a n <:+: wd x b m := by
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
  obtain ⟨q, rfl⟩ : ∃ q, m = p + n + q := ⟨m - (p + n), by omega⟩
  rw [wd_add, wd_add, show b + (p : ℤ) = a by omega]
  exact ⟨_, _, rfl⟩

lemma smooth_central (j : ℕ) : DB.Smooth (wd Kz (-(j : ℤ)) (2 * j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have key : ∀ i : ℕ, DB.Smooth (wd Kz (-(i : ℤ)) (2 * i + 1)) →
        DB.Smooth (wd Kz (-((P (i + 1) - 1 : ℕ) : ℤ)) (2 * (P (i + 1) - 1) + 1)) := by
      intro i hi
      have hP : i + 1 ≤ P (i + 1) := le_P _
      have hNX : NoTri (zsh (rs Kz (-(i : ℤ))) Kz) := noTri_Kz.zsh _
      have h0X : IsRS (zsh (rs Kz (-(i : ℤ))) Kz) 0 :=
        isRS_zsh.mpr (by simpa using isRS_rs noTri_Kz isRS_Kz (-(i : ℤ)))
      have e := wd_rs hNX h0X (2 * i + 1)
      rw [Dz_shift noTri_Kz isRS_Kz, Dz_Kz, wd_zsh, wd_zsh, rs_shift noTri_Kz isRS_Kz, zero_add,
        zero_add, show -(i : ℤ) + ((2 * i + 1 : ℕ) : ℤ) = ((i + 1 : ℕ) : ℤ) by push_cast; ring,
        (rs_Dz_nat _).1, rs_Kz_neg] at e
      have hs := DB.smooth_E hi (zsh (1 - (P (i + 1) : ℤ)) Kz 0)
      rw [← e] at hs
      convert hs using 2 <;> omega
    rcases Nat.lt_or_ge j 2 with h | h
    · have h1 : DB.Smooth (wd Kz (-((1 : ℕ) : ℤ)) (2 * 1 + 1)) := by
        rw [show wd Kz (-((1 : ℕ) : ℤ)) (2 * 1 + 1) = [true, false, true] by decide]
        exact DB.smooth_of_iter 2 (by decide) (by decide)
      interval_cases j
      · refine DB.smooth_infix ?_ h1
        rw [show wd Kz (-((1 : ℕ) : ℤ)) (2 * 1 + 1) = [true, false, true] by decide,
          show wd Kz (-((0 : ℕ) : ℤ)) (2 * 0 + 1) = [false] by decide]
        exact ⟨[true], [true], rfl⟩
      · exact h1
    · have hs := key (j - 1) (ih _ (by omega))
      rw [show j - 1 + 1 = j by omega] at hs
      have hg : j + 1 ≤ P j := by
        have := P_mono h
        have h3 : ∀ d, P 2 + d ≤ P (2 + d) := fun d => by
          induction d with
          | zero => simp
          | succ d ih => rw [show 2 + (d + 1) = 2 + d + 1 by ring, P_succ (2 + d)]
                         have := val_pos (k (2 + d)); omega
        have := h3 (j - 2)
        rw [P_two, show 2 + (j - 2) = j by omega] at this; omega
      exact DB.smooth_infix (wd_infix _ (by omega) (by omega)) hs

/-- The two-sided word `Kz` is smooth. -/
theorem Kz_mem_Xs : Kz ∈ Xs := by
  intro a n
  set j := a.natAbs + n
  exact DB.smooth_infix (wd_infix _ (by omega) (by push_cast; omega)) (smooth_central j)

lemma st_Kz : st Kz = 0 := by decide

lemma hd_Kz : hd Kz = Kz := by rw [hd, st_Kz]; exact zsh_zero Kz

lemma DD_Kz : DD Kz = Kz := by rw [DD, hd_Kz, Dz_Kz]

/-- The derivative at a site is `Kz` at the index of its run. -/
lemma DD_zsh_Kz {s a : ℕ} (h : P a ≤ s ∧ s < P (a + 1)) : DD (zsh s Kz) = zsh a Kz := by
  have : InRun Kz s a := by
    rw [InRun, st_Kz, hd_Kz, (rs_Dz_nat a).1, show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl,
      (rs_Dz_nat _).1]
    omega
  rw [this.DD_eq noTri_Kz, DD_Kz]

lemma exists_anc (n s : ℕ) : ∃ a, P^[n] a ≤ s ∧ s < P^[n] (a + 1) := by
  have h : ∃ b, s < P^[n] b := ⟨s + 1, le_P_iter n (s + 1)⟩
  refine ⟨Nat.find h - 1, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0]
      have : P^[n] 0 = 0 := Function.iterate_fixed P_zero n
      simp [this]
    · exact not_lt.mp (Nat.find_min h (by omega))
  · have h0 : 0 < Nat.find h := by
      by_contra h0
      have h1 := Nat.find_spec h
      rw [show Nat.find h = 0 by omega, Function.iterate_fixed P_zero n] at h1
      omega
    rw [Nat.sub_add_cancel h0]; exact Nat.find_spec h

/-- **Keys at the sites of `K`.** -/
theorem kz_Kz (n : ℕ) {a s : ℕ} (h : P^[n] a ≤ s ∧ s < P^[n] (a + 1)) :
    kz n (zsh s Kz) = keyK n a ∧ tl n (zsh s Kz) = P^[n] a - s ∧
      th n (zsh s Kz) = P^[n] (a + 1) - s := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = a := by simp only [Function.iterate_zero, id] at h; omega
    refine ⟨by simp [kz_zero, keyK, phs, Kz_nat], by simp [tl], by simp [th]⟩
  | succ n ih =>
    obtain ⟨k', hk⟩ := exists_anc 1 s
    simp only [Function.iterate_one] at hk
    simp only [Function.iterate_succ_apply'] at h
    have h1 : P^[n] a ≤ k' := by
      by_contra hc
      have := P_mono (show k' + 1 ≤ P^[n] a by omega); omega
    have h2 : k' < P^[n] (a + 1) := by
      by_contra hc
      have := P_mono (show P^[n] (a + 1) ≤ k' by omega); omega
    obtain ⟨i1, i2, i3⟩ := ih ⟨h1, h2⟩
    have hr : InRun Kz s k' := by
      rw [InRun, st_Kz, hd_Kz, (rs_Dz_nat _).1,
        show (k' : ℤ) + 1 = ((k' + 1 : ℕ) : ℤ) by push_cast; rfl, (rs_Dz_nat _).1]
      omega
    have hrs : ∀ b : ℕ, st (zsh s Kz) + rs (hd (zsh s Kz)) ((b : ℤ) - k') = P b - s := fun b => by
      rw [hr.st_eq noTri_Kz, hr.hd_eq noTri_Kz, hd_Kz, rs_shift noTri_Kz isRS_Kz, st_Kz,
        add_sub_cancel, (rs_Dz_nat b).1, (rs_Dz_nat k').1]; ring
    have e1 : tl (n + 1) (zsh s Kz) = P^[n + 1] a - s := by
      rw [tl, DD_zsh_Kz hk, i2, hrs, Function.iterate_succ_apply']
    have e2 : th (n + 1) (zsh s Kz) = P^[n + 1] (a + 1) - s := by
      rw [th, DD_zsh_Kz hk, i3, hrs, Function.iterate_succ_apply']
    refine ⟨?_, e1, e2⟩
    rw [kz_succ, DD_zsh_Kz hk, i1, ph, e1, zsh_apply, sub_add_cancel, Kz_nat,
      Function.iterate_succ_apply', k_P, keyK, keyK, phs_snoc]
    simp [zb]

end FG
end Kol
