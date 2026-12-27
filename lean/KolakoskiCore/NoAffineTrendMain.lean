/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.NoAffineTrendThm1
import KolakoskiCore.RangeK
import KolakoskiCore.PisotBand

/-!
# no-affine-trend, Theorem 1: `P(n) − βn` is unbounded for every real `β`

The proof assembles Steps 1–8. One result from the literature enters as a hypothesis:
`ChvatalBound` ([Ch]): the upper densities of 2s and of 1s in `K` are at most `0.50084`
(discharged in `ChvatalCert.lean`). Step 8 uses the narrow form of [HM] proved in
`PisotBand.lean` (`Kol.HM.no_pisot_in_band`): no Pisot number lies in `[1.499, 1.501]`.

Step 2 uses the range theorem for `K` (`Kol.RG.K_unbounded`, verified in full).
-/

namespace Kol.NAT

open Kol Finset Filter Topology Matrix

/-- [Ch]: the upper densities of 2s (`P n − n` of the first `n` letters) and of 1s
(`2n − P n`) are at most `0.50084`. -/
def ChvatalBound : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (P n : ℝ) - n ≤ (0.50084 + ε) * n ∧ 2 * (n : ℝ) - P n ≤ (0.50084 + ε) * n

lemma P_le_two (n : ℕ) : P n ≤ 2 * n := by
  have := valsum_le (pre n); rw [length_pre] at this; exact this

lemma D_eq (n : ℕ) : RG.D n = 2 * (P n : ℤ) - 3 * n := by
  induction n with
  | zero => simp [RG.D, RG.ht, P_zero]
  | succ n ih =>
    have e : RG.D (n + 1) = RG.D n + RG.sgn (k n) := by
      simp only [RG.D, RG.ht, sum_range_succ]
    rw [e, ih, P_succ]
    cases k n <;> simp [RG.sgn, val] <;> ring

/-- A positive slope cannot stay below a constant. -/
lemma not_eventually_le {a C : ℝ} (ha : 0 < a) :
    ¬ ∀ᶠ n : ℕ in atTop, a * n ≤ C := by
  intro h
  obtain ⟨N, hN⟩ := h.exists_forall_of_atTop
  obtain ⟨m, hm⟩ := exists_nat_gt (C / a)
  have := hN (max N m) (le_max_left _ _)
  have hm' : (m : ℝ) ≤ (max N m : ℕ) := by exact_mod_cast le_max_right N m
  rw [div_lt_iff₀ ha] at hm
  nlinarith

/-- **Step 1.** Under [Ch], a bounded residual forces `β ∈ [1.499, 1.501]`. -/
theorem step1 (hCh : ChvatalBound) {β C : ℝ} (hb : ∀ n : ℕ, |(P n : ℝ) - β * n| ≤ C) :
    1.499 ≤ β ∧ β ≤ 1.501 := by
  have hev := hCh 0.0001 (by norm_num)
  constructor
  · by_contra hlt
    push Not at hlt
    apply not_eventually_le (a := 1.49906 - β) (C := C) (by linarith)
    filter_upwards [hev] with n hn
    have := (abs_le.1 (hb n)).2
    nlinarith [hn.2]
  · by_contra hlt
    push Not at hlt
    apply not_eventually_le (a := β - 1.50094) (C := C) (by linarith)
    filter_upwards [hev] with n hn
    have := (abs_le.1 (hb n)).1
    nlinarith [hn.1]

/-- **Step 2.** `β ≠ 3/2`, by the range theorem. -/
theorem step2 {β C : ℝ} (hb : ∀ n : ℕ, |(P n : ℝ) - β * n| ≤ C) : β ≠ 3 / 2 := by
  rintro rfl
  obtain ⟨n, hn⟩ := RG.K_unbounded ⌈2 * C⌉₊
  have h1 : ((|RG.D n| : ℤ) : ℝ) = 2 * |(P n : ℝ) - 3 / 2 * n| := by
    rw [D_eq, Int.cast_abs]; push_cast
    rw [show (2 : ℝ) * P n - 3 * n = 2 * ((P n : ℝ) - 3 / 2 * n) by ring, abs_mul]; norm_num
  have h2 : ((⌈2 * C⌉₊ : ℕ) : ℝ) < ((|RG.D n| : ℤ) : ℝ) := by exact_mod_cast hn
  have h3 := Nat.le_ceil (2 * C)
  rw [h1] at h2
  linarith [hb n]

/-- **Theorem 1** (no affine trend), modulo [Ch]: for every real `β`, the residual
`P(n) − βn` is unbounded. -/
theorem thm1 (hCh : ChvatalBound) (β C : ℝ) :
    ¬ ∀ n : ℕ, |(P n : ℝ) - β * n| ≤ C := by
  intro hb
  obtain ⟨ha, hb'⟩ := step1 hCh hb
  have hne := step2 hb
  -- intervals deviate by at most `2C`
  have hP : ∀ x y : ℕ, x ≤ y → |Dv β x y| ≤ 2 * C := fun x y _ => by
    have e : Dv β x y = ((P y : ℝ) - β * y) - ((P x : ℝ) - β * x) := by unfold Dv; ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [hb x, hb y])
  -- Step 3: a window length
  have hpos : 0 < |β - 3 / 2| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (2 * C / |β - 3 / 2|)
  set L := L₀ + 1
  have hL : 0 < L := Nat.succ_pos _
  have hLC : 2 * C < (L : ℝ) * |β - 3 / 2| := by
    rw [div_lt_iff₀ hpos] at hL₀
    have : (L₀ : ℝ) ≤ L := by exact_mod_cast Nat.le_succ L₀
    nlinarith
  have h3 : OnePhase L := onePhase_of_bound (fun a b hab => hP a b hab) hLC
  -- Step 5
  obtain ⟨a, h, c₁, c₂, hh, h12, hc₁, hc₂, hw₁, hw₂⟩ := two_returns hL h3
  -- Steps 6 and 7
  have he := tendsto_e hL h3 hc₁ h12 hc₂ hw₁ hw₂ hh hP
  have hd := tendsto_d hL h3 hc₁ h12 hc₂ hw₁ hw₂ hh
  have hdm : ∀ m, ((cnt L c₁ c₂ ⬝ᵥ ((Mx L ^ m) *ᵥ (fun _ => 1)) : ℤ) : ℝ) =
      ((Pn m c₂ - Pn m c₁ : ℕ) : ℝ) := fun m => by
    rw [← d_eq_matrix hL h3 m h12.le]; push_cast; rfl
  have hinf : Tendsto (fun n => ((cnt L c₁ c₂ ⬝ᵥ (Mx L ^ n) *ᵥ (fun _ => 1) : ℤ) : ℝ))
      atTop atTop := by simpa only [hdm] using hd
  have hdiff : Tendsto (fun n => ((cnt L c₁ c₂ ⬝ᵥ (Mx L ^ (n + 1)) *ᵥ (fun _ => 1) : ℤ) : ℝ) -
      β * (cnt L c₁ c₂ ⬝ᵥ (Mx L ^ n) *ᵥ (fun _ => 1) : ℤ)) atTop (𝓝 0) := by
    refine he.congr fun m => ?_
    rw [hdm, hdm, Dv_nat β (Pn_mono m h12.le), ← Pn_succ, ← Pn_succ]
  obtain ⟨hint, -, hconj⟩ := step7_pisot (Mx L) (cnt L c₁ c₂) (fun _ => 1) ha hb' hinf hdiff
  -- Step 8: no Pisot number in the band
  exact Kol.HM.no_pisot_in_band ha hb' hint hconj

end Kol.NAT
