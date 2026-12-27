/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.AddressRank

/-!
# Covering rank of a biased fixed law (`address-spectrum`, Theorem B and (7))

* `Tight W`: tightness in density, `∀ ε > 0, ∃ C`, the upper density of `{m | W m > C}` is `≤ ε`.
* `rate_of_tight`: the averaging argument of Theorem B(c).
* `collision n`: the collision probability of `n`-letter words; `rank_collision`: a mass `u`
  covered by width `x` has `u - 2n b⁻ᵐ ≤ 4 √(x · collision n)` (Theorem B(d)).
* `theoremB`, `theoremB_collision`, `theoremB_quantitative`: the published statements.
-/

namespace Kol
namespace TZ

open TT Set MeasureTheory Filter Topology
open OM (cpl)

/-! ### Averaging -/

/-- Number of `m < M` with `W m > C`. -/
noncomputable def bad (W : ℕ → ℝ) (C : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M, if C < W m then 1 else 0

/-- Tightness in density. -/
def Tight (W : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ C : ℝ, limsup (fun M : ℕ => bad W C M / M) atTop ≤ ε

lemma bad_nonneg (W : ℕ → ℝ) (C : ℝ) (M : ℕ) : 0 ≤ bad W C M :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma bad_le (W : ℕ → ℝ) (C : ℝ) (M : ℕ) : bad W C M ≤ M := by
  calc _ ≤ ∑ _m ∈ Finset.range M, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = M := by simp

lemma bad_anti (W : ℕ → ℝ) {C C' : ℝ} (h : C ≤ C') (M : ℕ) : bad W C' M ≤ bad W C M :=
  Finset.sum_le_sum fun m _ => by
    by_cases h1 : C' < W m
    · simp [h1, h.trans_lt h1]
    · simp only [h1, ite_false]; split_ifs <;> norm_num

lemma bad_div_bounds (W : ℕ → ℝ) (C : ℝ) (M : ℕ) : 0 ≤ bad W C M / M ∧ bad W C M / M ≤ 1 :=
  ⟨div_nonneg (bad_nonneg _ _ _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (bad_le _ _ _) (Nat.cast_nonneg _)⟩

lemma Tight.eventually {W : ℕ → ℝ} (hW : Tight W) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, bad W C M ≤ ε * M := by
  obtain ⟨C, hC⟩ := hW (ε / 2) (by positivity)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  have h := eventually_lt_of_limsup_lt (hC.trans_lt (half_lt_self hε))
    (isBoundedUnder_of ⟨1, fun M => (bad_div_bounds W C M).2⟩)
  filter_upwards [h, eventually_gt_atTop 0] with M hM hM0
  rw [div_lt_iff₀ (by exact_mod_cast hM0)] at hM
  exact (bad_anti W (le_max_left _ _) M).trans hM.le

lemma sum_shift (r : ℕ → ℝ) (h M : ℕ) : ∑ m ∈ Finset.range M, (r (m + h) - r m) =
    ∑ i ∈ Finset.range h, (r (M + i) - r i) := by
  have h1 := Finset.sum_range_add r M h
  have h2 := Finset.sum_range_add r h M
  rw [add_comm h M, h1] at h2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp only [fun m => add_comm m h]
  linarith

section Avg

variable {r W : ℕ → ℝ} {L β C : ℝ} {h m₀ : ℕ}

lemma lip (hL : ∀ m, r (m + 1) ≤ r m + L) (m h : ℕ) : r (m + h) ≤ r m + h * L := by
  induction h with
  | zero => simp
  | succ h ih => rw [← add_assoc]; push_cast; linarith [hL (m + h)]

/-- Upper averaging. -/
lemma avg_upper (hm : Monotone r) (hL : ∀ m, r (m + 1) ≤ r m + L) (hL0 : 0 ≤ L) (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hh : ∀ m, m₀ ≤ m → r (m + h) ≤ r m + h * β + W m) (M : ℕ) :
    h * r M ≤ M * (h * β + C) + (h * L - (h * β + C)) * bad W C M + (h * L * m₀ + h * r h) := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : ∀ m ∈ Finset.range M, r (m + h) - r m ≤ (h * β + C) +
      (h * L - (h * β + C)) * (if C < W m then 1 else 0) + h * L * (if m < m₀ then 1 else 0) := by
    intro m _
    have a1 := lip hL m h
    have a2 : 0 ≤ h * β + C := by positivity
    have a3 : 0 ≤ h * L := by positivity
    by_cases b1 : m < m₀
    · split_ifs <;> linarith
    · have a4 := hh m (not_lt.mp b1)
      by_cases b2 : C < W m
      · simp only [b2, b1, ite_true, ite_false]; linarith
      · simp only [b2, b1, ite_false]; linarith [not_lt.mp b2]
  have h2 := Finset.sum_le_sum h1
  rw [sum_shift, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : ∑ m ∈ Finset.range M, (if m < m₀ then (1 : ℝ) else 0) ≤ m₀ := by
    rw [Finset.sum_boole]
    exact_mod_cast (Finset.card_le_card (t := Finset.range m₀) fun m hm => by
      simpa using (Finset.mem_filter.mp hm).2).trans (Finset.card_range _).le
  have h4 : ∑ i ∈ Finset.range h, (r M - r h) ≤ ∑ i ∈ Finset.range h, (r (M + i) - r i) :=
    Finset.sum_le_sum fun i hi => sub_le_sub (hm (Nat.le_add_right _ _))
      (hm (Finset.mem_range.mp hi).le)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ h * L by positivity)
  rw [bad]; linarith

/-- Lower averaging. -/
lemma avg_lower (hm : Monotone r) (hL : ∀ m, r (m + 1) ≤ r m + L) (hL0 : 0 ≤ L) (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hh : ∀ m, m₀ ≤ m → r m + h * β - W m ≤ r (m + h)) (M : ℕ) :
    M * (h * β - C) - h * β * bad W C M - (h * β * m₀ + h * (h * L) - h * r 0) ≤ h * r M := by
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : ∀ m ∈ Finset.range M, (h * β - C) - h * β * (if C < W m then 1 else 0) -
      h * β * (if m < m₀ then 1 else 0) ≤ r (m + h) - r m := by
    intro m _
    have a1 := hm (Nat.le_add_right m h)
    have a2 : 0 ≤ h * β := by positivity
    by_cases b1 : m < m₀
    · split_ifs <;> linarith
    · have a4 := hh m (not_lt.mp b1)
      by_cases b2 : C < W m
      · simp only [b2, b1, ite_true, ite_false]; linarith
      · simp only [b2, b1, ite_false]; linarith [not_lt.mp b2]
  have h2 := Finset.sum_le_sum h1
  rw [sum_shift, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : ∑ m ∈ Finset.range M, (if m < m₀ then (1 : ℝ) else 0) ≤ m₀ := by
    rw [Finset.sum_boole]
    exact_mod_cast (Finset.card_le_card (t := Finset.range m₀) fun m hm => by
      simpa using (Finset.mem_filter.mp hm).2).trans (Finset.card_range _).le
  have h4 : ∑ i ∈ Finset.range h, (r (M + i) - r i) ≤ ∑ i ∈ Finset.range h, (r M + h * L - r 0) :=
    Finset.sum_le_sum fun i hi => sub_le_sub ((lip hL M i).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) hL0) _))
      (hm (Nat.zero_le _))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ h * β by positivity)
  rw [bad]; linarith

end Avg

lemma eventually_const_le {K η : ℝ} (hη : 0 < η) : ∀ᶠ M : ℕ in atTop, K ≤ η * M :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_ge_atTop K

/-- **Theorem B(c), averaging.** -/
theorem rate_of_tight {r s : ℕ → ℝ} {L β : ℝ} (hr : Monotone r) (hs : Monotone s)
    (hrL : ∀ m, r (m + 1) ≤ r m + L) (hsL : ∀ m, s (m + 1) ≤ s m + L) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (h1 : ∀ h : ℕ, ∀ᶠ m in atTop, r (m + h) ≤ h * β + s m)
    (h2 : ∀ h : ℕ, ∀ᶠ m in atTop, h * β + r m ≤ s (m + h)) (hW : Tight fun m => s m - r m) :
    Tendsto (fun m => r m / m) atTop (𝓝 β) ∧ Tendsto (fun m => s m / m) atTop (𝓝 β) := by
  set W := fun m => s m - r m with hWd
  have main : ∀ η > 0, ∀ᶠ M : ℕ in atTop,
      r M ≤ (β + η) * M ∧ (β - η) * M ≤ s M ∧ s M - r M ≤ η * M := by
    intro η hη
    set ε := min (1 / 2) (η / (4 * (L + β + 1))) with hε
    have hD : 0 < 4 * (L + β + 1) := by positivity
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε * (4 * (L + β + 1)) ≤ η := by
      rw [← le_div_iff₀ hD]; exact min_le_right _ _
    have hεL : ε * L ≤ η / 4 := by nlinarith
    have hεβ : ε * β ≤ η / 4 := by nlinarith
    obtain ⟨C, hC, hbad⟩ := hW.eventually hε0
    obtain ⟨h, hh⟩ := exists_nat_gt (4 * C / η)
    have hh0 : (0 : ℝ) < h := lt_of_le_of_lt (by positivity) hh
    have hCh : C ≤ h * (η / 4) := by rw [div_lt_iff₀ hη] at hh; linarith
    obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (h1 h)
    obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp (h2 h)
    have up := avg_upper (W := W) (m₀ := m₁) (h := h) (C := C) hr hrL hL hβ hC
      fun m hm => by have := hm₁ m hm; simp only [hWd]; linarith
    have lo := avg_lower (W := W) (m₀ := m₂) (h := h) (C := C) hs hsL hL hβ hC
      fun m hm => by have := hm₂ m hm; simp only [hWd]; linarith
    filter_upwards [hbad, eventually_const_le (K := h * L * m₁ + h * r h)
        (show 0 < h * (η / 4) by positivity),
      eventually_const_le (K := h * β * m₂ + h * (h * L) - h * s 0)
        (show 0 < h * (η / 4) by positivity),
      eventually_const_le (K := C + L) (show 0 < η / 2 by positivity),
      eventually_ge_atTop 4] with M b1 b2 b3 b4 b5
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have bn := bad_nonneg W C M
    have hhL : (0 : ℝ) ≤ h * L := by positivity
    have hhβ : (0 : ℝ) ≤ h * β := by positivity
    refine ⟨?_, ?_, ?_⟩
    · have c1 : (h * L - (h * β + C)) * bad W C M ≤ h * L * (ε * M) :=
        (mul_le_mul_of_nonneg_right (by linarith) bn).trans (mul_le_mul_of_nonneg_left b1 hhL)
      have c2 : h * L * (ε * M) ≤ h * (η / 4) * M := by
        have := mul_le_mul_of_nonneg_left hεL (show (0 : ℝ) ≤ h * M by positivity); linarith
      have c3 : M * C ≤ M * (h * (η / 4)) := mul_le_mul_of_nonneg_left hCh hM0
      have c4 : (0 : ℝ) ≤ h * (η / 4) * M := by positivity
      refine le_of_mul_le_mul_left ?_ hh0
      linarith [up M]
    · have c1 : h * β * bad W C M ≤ h * β * (ε * M) := mul_le_mul_of_nonneg_left b1 hhβ
      have c2 : h * β * (ε * M) ≤ h * (η / 4) * M := by
        have := mul_le_mul_of_nonneg_left hεβ (show (0 : ℝ) ≤ h * M by positivity); linarith
      have c3 : M * C ≤ M * (h * (η / 4)) := mul_le_mul_of_nonneg_left hCh hM0
      have c4 : (0 : ℝ) ≤ h * (η / 4) * M := by positivity
      refine le_of_mul_le_mul_left ?_ hh0
      linarith [lo M]
    · set k := ⌊ε * M⌋₊ + 1 with hk
      have k1 : ε * M < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
      have k2 : (k : ℝ) ≤ ε * M + 1 := by
        rw [hk]; push_cast; linarith [Nat.floor_le (show 0 ≤ ε * M by positivity)]
      have k3 : k ≤ M := by
        have : (k : ℝ) ≤ M := by
          have e1 : ε * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM0
          have e2 : (4 : ℝ) ≤ M := by exact_mod_cast b5
          linarith
        exact_mod_cast this
      obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, M - k ≤ m ∧ m < M ∧ W m ≤ C := by
        by_contra hcon
        push Not at hcon
        have : (k : ℝ) ≤ bad W C M := by
          calc (k : ℝ) = ∑ _m ∈ Finset.Ico (M - k) M, (1 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.sub_sub_self k3]
            _ = ∑ m ∈ Finset.Ico (M - k) M, if C < W m then (1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun m hm => by
                  rw [Finset.mem_Ico] at hm; rw [ite_eq_left (hcon m hm.1 hm.2)]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
                (fun m hm => Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2)
                fun _ _ _ => by split_ifs <;> norm_num
        linarith
      have k4 := lip hsL m (M - m)
      rw [Nat.add_sub_cancel' hm2.le] at k4
      have k5 := hr hm2.le
      have k6 : ((M - m : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : M - m ≤ k)
      have k7 := mul_le_mul_of_nonneg_right (k6.trans k2) hL
      have k8 := mul_le_mul_of_nonneg_right hεL hM0
      simp only [hWd] at hm3
      have k9 : (0 : ℝ) ≤ η * M := by positivity
      linarith
  have fin : ∀ f : ℕ → ℝ, (∀ η > 0, ∀ᶠ M : ℕ in atTop, |f M - β * M| ≤ η * M) →
      Tendsto (fun m => f m / m) atTop (𝓝 β) := by
    intro f hf
    rw [Metric.tendsto_atTop']
    intro η hη
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hf (η / 2) (by positivity)).and (eventually_gt_atTop 0))
    refine ⟨N, fun M hM => ?_⟩
    obtain ⟨h3, h4⟩ := hN M (le_of_lt hM)
    have h5 : (0 : ℝ) < M := by exact_mod_cast h4
    rw [Real.dist_eq, show f M / M - β = (f M - β * M) / M by field_simp, abs_div, abs_of_pos h5,
      div_lt_iff₀ h5]
    exact h3.trans_lt (mul_lt_mul_of_pos_right (by linarith) h5)
  constructor <;> refine fin _ fun η hη => ?_
  · filter_upwards [main (η / 2) (by positivity)] with M hM
    have : (0 : ℝ) ≤ η * M := by positivity
    rw [abs_le]; constructor <;> linarith [hM.1, hM.2.1, hM.2.2]
  · filter_upwards [main (η / 2) (by positivity)] with M hM
    have : (0 : ℝ) ≤ η * M := by positivity
    rw [abs_le]; constructor <;> linarith [hM.1, hM.2.1, hM.2.2]

/-- **(7), averaging.** If `r` grows at rate at least `sγ` for every `γ < β`, the set of large
spreads has lower density at least `(s - 1)β / (L - β)`. -/
theorem density_of_growth {r W : ℕ → ℝ} {L β s : ℝ} (hr : Monotone r)
    (hrL : ∀ m, r (m + 1) ≤ r m + L) (hβ : 0 < β) (hβL : β < L)
    (h1 : ∀ h : ℕ, ∀ᶠ m in atTop, r (m + h) ≤ r m + h * β + W m)
    (hg : ∀ γ < β, 0 < γ → ∃ K, ∀ᶠ m : ℕ in atTop, s * γ * m - K ≤ r m) (C : ℝ) :
    (s - 1) * β / (L - β) ≤ liminf (fun M : ℕ => bad W C M / M) atTop := by
  refine le_of_forall_lt fun a ha => ?_
  obtain ⟨a', haa, ha'⟩ := exists_between ha
  refine haa.trans_le ?_
  refine le_liminf_of_le (isBoundedUnder_of ⟨1, fun M => (bad_div_bounds W C M).2⟩).isCoboundedUnder_ge ?_
  rcases le_or_gt a' 0 with h0 | h0
  · exact Eventually.of_forall fun M => h0.trans (bad_div_bounds W C M).1
  have hLβ : 0 < L - β := by linarith
  rw [lt_div_iff₀ hLβ] at ha'
  set g := (s - 1) * β - a' * (L - β) with hgd
  have hg0 : 0 < g := by rw [hgd]; linarith
  have hs1 : 1 < s := by
    by_contra hc
    have h3 : (s - 1) * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le
    have h4 : 0 < a' * (L - β) := mul_pos h0 hLβ
    linarith
  -- the comparison rate
  obtain ⟨γ, hγ0, hγβ, hγ⟩ : ∃ γ, 0 < γ ∧ γ < β ∧ s * β - g / 4 ≤ s * γ := by
    refine ⟨max (β / 2) (β - g / (4 * s)), lt_max_of_lt_left (by linarith), max_lt (by linarith) ?_, ?_⟩
    · have : 0 < g / (4 * s) := by positivity
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (le_max_right (β / 2) (β - g / (4 * s)))
        (show 0 ≤ s by linarith)
      refine le_trans (le_of_eq ?_) h3
      field_simp
  obtain ⟨K, hK⟩ := hg γ hγβ hγ0
  set C' := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  obtain ⟨h, hh⟩ := exists_nat_gt (max (4 * C' / g) (C' / (L - β)))
  have hh0 : (0 : ℝ) < h := lt_of_le_of_lt (le_max_of_le_left (by positivity)) hh
  have hCh : C' ≤ h * (g / 4) := by
    have := (le_max_left _ _).trans_lt hh; rw [div_lt_iff₀ hg0] at this; linarith
  have hCh' : C' ≤ h * (L - β) := by
    have := (le_max_right _ _).trans_lt hh; rw [div_lt_iff₀ hLβ] at this; linarith
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (h1 h)
  have up := avg_upper (W := W) (m₀ := m₁) (h := h) (C := C') hr hrL (by linarith) hβ.le hC' hm₁
  filter_upwards [hK, eventually_const_le (K := h * L * m₁ + h * r h + h * K)
      (show 0 < h * (g / 4) by positivity), eventually_gt_atTop 0] with M c1 c2 c3
  have hM0 : (0 : ℝ) < M := by exact_mod_cast c3
  rw [le_div_iff₀ hM0]
  refine le_trans ?_ (bad_anti W (le_max_left C 0) M)
  by_contra hcon
  push Not at hcon
  have d1 : (h * L - (h * β + C')) * bad W C' M ≤ h * (L - β) * (a' * M) :=
    mul_le_mul (by linarith) hcon.le (bad_nonneg _ _ _) (by positivity)
  have d2 : M * C' ≤ M * (h * (g / 4)) := mul_le_mul_of_nonneg_left hCh hM0.le
  have d3 := mul_le_mul_of_nonneg_left c1 hh0.le
  have d4 := mul_le_mul_of_nonneg_right hγ (show (0 : ℝ) ≤ h * M by positivity)
  have d5 : h * M * ((s - 1) * β) = h * M * g + h * (L - β) * (a' * M) := by rw [hgd]; ring
  have d6 : 0 < h * M * g := by positivity
  linarith [up M]

/-! ### Collisions -/

/-- The word `x₀ … x_{n-1}`. -/
def fw (n : ℕ) (x : ℤ → Bool) : Fin n → Bool := fun i => x i

/-- The collision probability `Σ_w μ[w]²` of `n`-letter words. -/
noncomputable def collision (μ : Measure (ℤ → Bool)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Bool, μ.real {x | fw n x = w} ^ 2

variable {μ : Measure (ℤ → Bool)}

lemma collision_nonneg (n : ℕ) : 0 ≤ collision μ n := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma measurableSet_fw (n : ℕ) (w : Fin n → Bool) : MeasurableSet {x : ℤ → Bool | fw n x = w} :=
  have h : Measurable (fw n) := Measurable.of_eval fun i : Fin n => measurable_pi_apply (i : ℤ)
  h (measurableSet_singleton w)

/-- Sites of letter `c` whose `m`-tile contains `[k, k+n)`. -/
def Win (m n : ℕ) (k : ℤ) (c : Bool) : Set (ℤ → Bool) :=
  {x | x ∈ Xs ∧ x 0 = c ∧ tl m x ≤ k ∧ k + n ≤ th m x}

/-- The address and the letter determine the word on a window inside the tile. -/
lemma sum_win_sq (hμ : μ ∈ MX) (m n : ℕ) (k : ℤ) (c : Bool) :
    ∑ u : Fin m → Fin 3, μ.real ({x | addr m x = u} ∩ Win m n k c) ^ 2 ≤ collision μ n := by
  have := MX.prob hμ
  let P : (Fin m → Fin 3) → (Fin n → Bool) → ℝ := fun u w =>
    μ.real ({x | addr m x = u} ∩ (Win m n k c ∩ {x | fw n (zsh k x) = w}))
  have h1 : ∀ u, μ.real ({x | addr m x = u} ∩ Win m n k c) ^ 2 ≤ ∑ w, P u w ^ 2 := by
    intro u
    rcases ({x | addr m x = u} ∩ Win m n k c).eq_empty_or_nonempty with h | ⟨y, hy1, hy2⟩
    · rw [h, measureReal_empty]
      exact le_trans (by norm_num) (Finset.sum_nonneg fun w _ => sq_nonneg (P u w))
    · have e : {x | addr m x = u} ∩ Win m n k c =
          {x | addr m x = u} ∩ (Win m n k c ∩ {x | fw n (zsh k x) = fw n (zsh k y)}) := by
        ext x
        refine ⟨fun hx => ⟨hx.1, hx.2, ?_⟩, fun hx => ⟨hx.1, hx.2.1⟩⟩
        obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
        obtain ⟨-, -, h3⟩ := addr_eq m hx2 hy2.1 (hx1.trans (Eq.symm hy1))
        funext i
        have h4 := h3 (i + k) (by omega) (by have := i.2; omega)
        rw [hx3, hy2.2.1] at h4
        change x (i + k) = y (i + k)
        revert h4; cases x (i + k) <;> cases y (i + k) <;> cases c <;> simp
      rw [e]
      exact Finset.single_le_sum (f := fun w => P u w ^ 2) (fun w _ => sq_nonneg _)
        (Finset.mem_univ (fw n (zsh k y)))
  have h2 : ∀ w, ∑ u, P u w ^ 2 ≤ μ.real {x | fw n x = w} ^ 2 := by
    intro w
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun u _ => measureReal_nonneg).trans ?_
    rw [sum_addr_inter]
    refine pow_le_pow_left₀ measureReal_nonneg ?_ 2
    calc _ ≤ μ.real (zsh k ⁻¹' {x | fw n x = w}) := measureReal_mono inter_subset_right
      _ = _ := by
        rw [measureReal_def, (mp_zsh hμ k).measure_preimage (measurableSet_fw n w).nullMeasurableSet]
        rfl
  calc _ ≤ ∑ u, ∑ w, P u w ^ 2 := Finset.sum_le_sum fun u _ => h1 u
    _ = ∑ w, ∑ u, P u w ^ 2 := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun w _ => h2 w

/-- For a fixed law the boundary probability is exactly `b⁻ᵐ`. -/
lemma Aset_fixed (hμ : μ ∈ MX) (hf : Palm μ = μ) (m : ℕ) : μ.real (Aset m) = ((mb μ) ^ m)⁻¹ := by
  rw [MX.Aset_real hμ, Finset.prod_congr rfl fun i _ => by
    rw [Function.iterate_fixed hf i, Bs_real hμ, hf], Finset.prod_const, Finset.card_range, inv_pow]

/-- The origin lies in a tile of fewer than `N` sites with probability at most `N b⁻ᵐ`. -/
lemma short_tile_le (hμ : μ ∈ MX) (hf : Palm μ = μ) (m N : ℕ) :
    μ.real {x | x ∈ Xs ∧ th m x - tl m x < N} ≤ N * ((mb μ) ^ m)⁻¹ := by
  have := MX.prob hμ
  calc _ ≤ μ.real (⋃ j ∈ Finset.range N, zsh (-(j : ℤ)) ⁻¹' Aset m) := by
        refine measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)
        have h1 := tl_nonpos_th_pos m hx.1
        have h2 := hx.2
        refine mem_biUnion (x := (-tl m x).toNat) (by
          simp only [Finset.coe_range, mem_Iio]; omega) ?_
        change zsh (-(((-tl m x).toNat : ℕ) : ℤ)) x ∈ Aset m
        rw [show -(((-tl m x).toNat : ℕ) : ℤ) = tl m x by omega]
        exact (ends_mem_Aset m hx.1).1
    _ ≤ ∑ j ∈ Finset.range N, μ.real (zsh (-(j : ℤ)) ⁻¹' Aset m) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _j ∈ Finset.range N, ((mb μ) ^ m)⁻¹ := Finset.sum_congr rfl fun j _ => by
        rw [measureReal_def, (mp_zsh hμ _).measure_preimage (measurableSet_Aset m).nullMeasurableSet,
          ← Aset_fixed hμ hf]; rfl
    _ = _ := by simp

/-- **Theorem B(d)**: covering mass `u` with width `x` forces collisions. -/
theorem rank_collision (hμ : μ ∈ MX) (hf : Palm μ = μ) (m n : ℕ) {x u : ℝ}
    (h : AS.Coverable (pm μ m) x u) :
    u - 2 * n * ((mb μ) ^ m)⁻¹ ≤ 4 * √(x * collision μ n) := by
  have := MX.prob hμ
  obtain ⟨φ, hφ, hw, hm⟩ := h
  let S : Set (ℤ → Bool) := {x | x ∈ Xs ∧ th m x - tl m x < (2 * n : ℕ)}
  let Q : ℤ → Bool → (Fin m → Fin 3) → ℝ := fun k c v =>
    μ.real ({x | addr m x = v} ∩ Win m n k c)
  have h1 : ∀ v, pm μ m v ≤ μ.real ({x | addr m x = v} ∩ S) +
      (Q 0 false v + Q 0 true v + (Q (-n) false v + Q (-n) true v)) := by
    intro v
    have hsub : {x | addr m x = v} ∩ Xs ⊆ ({x | addr m x = v} ∩ S) ∪
        ((({x | addr m x = v} ∩ Win m n 0 false) ∪ ({x | addr m x = v} ∩ Win m n 0 true)) ∪
        (({x | addr m x = v} ∩ Win m n (-n) false) ∪ ({x | addr m x = v} ∩ Win m n (-n) true))) := by
      rintro x ⟨hx1, hx2⟩
      have h3 := tl_nonpos_th_pos m hx2
      by_cases h4 : th m x - tl m x < (2 * n : ℕ)
      · exact Or.inl ⟨hx1, hx2, h4⟩
      · refine Or.inr ?_
        push_cast at h4
        by_cases h5 : (n : ℤ) ≤ th m x
        · left
          cases hc : x 0
          · exact Or.inl ⟨hx1, hx2, hc, by omega, by omega⟩
          · exact Or.inr ⟨hx1, hx2, hc, by omega, by omega⟩
        · right
          cases hc : x 0
          · exact Or.inl ⟨hx1, hx2, hc, by omega, by omega⟩
          · exact Or.inr ⟨hx1, hx2, hc, by omega, by omega⟩
    have e : pm μ m v = μ.real ({x | addr m x = v} ∩ Xs) := by
      rw [pm]
      refine measureReal_congr ?_
      filter_upwards [ae_Xs hμ] with x hx
      exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    rw [e]
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
    exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _))
  have h2 : ∑ v, φ v * μ.real ({x | addr m x = v} ∩ S) ≤ 2 * n * ((mb μ) ^ m)⁻¹ := by
    calc _ ≤ ∑ v, μ.real ({x | addr m x = v} ∩ S) :=
          Finset.sum_le_sum fun v _ => mul_le_of_le_one_left measureReal_nonneg (hφ v).2
      _ = μ.real S := sum_addr_inter m S
      _ ≤ _ := by have := short_tile_le hμ hf m (2 * n); rwa [show ((2 * n : ℕ) : ℝ) = 2 * n by push_cast; ring] at this
  have h3 : ∀ k c, ∑ v, φ v * Q k c v ≤ √(x * collision μ n) := by
    intro k c
    refine Real.le_sqrt_of_sq_le ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul ?_ (sum_win_sq hμ m n k c)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((Finset.sum_nonneg fun v _ => (hφ v).1).trans hw)))
    refine le_trans (Finset.sum_le_sum fun v _ => ?_) hw
    rw [sq]; exact mul_le_of_le_one_left (hφ v).1 (hφ v).2
  have h4 : ∑ v, φ v * pm μ m v ≤ ∑ v, φ v * μ.real ({x | addr m x = v} ∩ S) +
      (∑ v, φ v * Q 0 false v + ∑ v, φ v * Q 0 true v +
        (∑ v, φ v * Q (-n) false v + ∑ v, φ v * Q (-n) true v)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h1 v) (hφ v).1
  linarith [h3 0 false, h3 0 true, h3 (-n) false, h3 (-n) true]

/-- **Theorem B(d)**: polynomial collision decay `n⁻ˢ` makes the rank grow at rate `s log g` for
every `g < b`. -/
theorem rank_growth (hμ : μ ∈ MX) (hf : Palm μ = μ) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (hu1 : u ≤ 1) (hO : (collision μ) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-s)) {γ : ℝ} (hγ0 : 0 < γ)
    (hγ : γ < Real.log (mb μ)) :
    ∃ K, ∀ᶠ m : ℕ in atTop, s * γ * m - K ≤ Real.log (Rk μ m u) := by
  have := MX.prob hμ
  obtain ⟨c, hc0, hc⟩ := hO.exists_pos
  rw [Asymptotics.IsBigOWith] at hc
  set A := u ^ 2 / (64 * c) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨-(Real.log A - s * Real.log 2), ?_⟩
  have hexp : Tendsto (fun m : ℕ => Real.exp (γ * m)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ0)
  have hfl : Tendsto (fun m : ℕ => ⌊Real.exp (γ * m)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hexp
  have hsm : Tendsto (fun m : ℕ => 2 * Real.exp (γ * m) * ((mb μ) ^ m)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 2 * Real.exp (γ - Real.log (mb μ)) ^ m) atTop (𝓝 (2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).const_mul 2
    rw [mul_zero] at h1
    refine h1.congr fun m => ?_
    rw [Real.exp_sub, Real.exp_log (mb_pos hμ), div_pow, ← Real.exp_nat_mul, mul_comm (m : ℝ)]
    ring
  filter_upwards [hfl.eventually hc, hfl.eventually_ge_atTop 1,
    hsm.eventually (gt_mem_nhds (half_pos hu))] with m h1 h2 h3
  set n := ⌊Real.exp (γ * m)⌋₊ with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
  have hn1 : (n : ℝ) ≤ Real.exp (γ * m) := Nat.floor_le (Real.exp_pos _).le
  have hn2 : Real.exp (γ * m) / 2 ≤ n := by
    have h4 := Nat.lt_floor_add_one (Real.exp (γ * m))
    have h5 : (1 : ℝ) ≤ n := by exact_mod_cast h2
    rw [← hn] at h4; linarith
  rw [Real.norm_of_nonneg (collision_nonneg n), Real.norm_of_nonneg (by positivity)] at h1
  have hR : A * (n : ℝ) ^ s ≤ Rk μ m u := by
    refine le_csInf (feasible (sum_pm m) hu1) fun x hx => ?_
    have h4 := rank_collision hμ hf m n hx.2
    have h5 : 2 * n * ((mb μ) ^ m)⁻¹ ≤ 2 * Real.exp (γ * m) * ((mb μ) ^ m)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (pow_pos (mb_pos hμ) m).le)
    have h6 : u / 8 ≤ √(x * collision μ n) := by linarith
    have h7 := (Real.le_sqrt (by positivity) (mul_nonneg hx.1 (collision_nonneg n))).mp h6
    have h8 : (u / 8) ^ 2 ≤ x * (c * (n : ℝ) ^ (-s)) :=
      h7.trans (mul_le_mul_of_nonneg_left h1 hx.1)
    rw [Real.rpow_neg hn0.le] at h8
    have h9 : 0 < (n : ℝ) ^ s := by positivity
    rw [hA, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h10 := mul_le_mul_of_nonneg_right h8 h9.le
    rw [show x * (c * ((n : ℝ) ^ s)⁻¹) * (n : ℝ) ^ s = x * c by field_simp] at h10
    linarith
  have hE : (Real.exp (γ * m) / 2) ^ s ≤ (n : ℝ) ^ s :=
    Real.rpow_le_rpow (by positivity) hn2 hs.le
  have hF := Real.log_le_log (by positivity) ((mul_le_mul_of_nonneg_left hE hA0.le).trans hR)
  rw [Real.log_mul hA0.ne' (by positivity), Real.log_rpow (by positivity),
    Real.log_div (Real.exp_ne_zero _) two_ne_zero, Real.log_exp] at hF
  linarith

/-! ### The published statements -/

/-- `W_m = log (R_m(v) / R_m(u))`. -/
noncomputable def spread (μ : Measure (ℤ → Bool)) (u v : ℝ) (m : ℕ) : ℝ :=
  Real.log (Rk μ m v / Rk μ m u)

section Final

variable {u v : ℝ}

lemma Rk_pos [IsProbabilityMeasure μ] (hu : 0 < u) (hu1 : u ≤ 1) (m : ℕ) : 0 < Rk μ m u :=
  hu.trans_le (le_rank (sum_pm m) (pm_nonneg m) hu1)

lemma log_Rk_mono [IsProbabilityMeasure μ] (hu : 0 < u) (hu1 : u ≤ 1) :
    Monotone fun m => Real.log (Rk μ m u) :=
  monotone_nat_of_le_succ fun m => Real.log_le_log (Rk_pos hu hu1 m) (Rk_mono m hu1).1

lemma log_Rk_succ [IsProbabilityMeasure μ] (hu : 0 < u) (hu1 : u ≤ 1) (m : ℕ) :
    Real.log (Rk μ (m + 1) u) ≤ Real.log (Rk μ m u) + Real.log 3 := by
  rw [add_comm (Real.log _), ← Real.log_mul (by norm_num) (Rk_pos hu hu1 m).ne']
  exact Real.log_le_log (Rk_pos hu hu1 _) (Rk_mono m hu1).2

lemma spread_eq [IsProbabilityMeasure μ] (hu : 0 < u) (hu1 : u ≤ 1) (hv : 0 < v) (hv1 : v ≤ 1)
    (m : ℕ) : spread μ u v m = Real.log (Rk μ m v) - Real.log (Rk μ m u) :=
  Real.log_div (Rk_pos hv hv1 m).ne' (Rk_pos hu hu1 m).ne'

lemma log_fixed_rank (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (hne : μ.map cpl ≠ μ)
    (hf : Palm μ = μ) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) (h : ℕ) : ∀ᶠ m in atTop,
      Real.log (Rk μ (m + h) u) ≤ h * Real.log (mb μ) + Real.log (Rk μ m v) ∧
      h * Real.log (mb μ) + Real.log (Rk μ m u) ≤ Real.log (Rk μ (m + h) v) := by
  have := MX.prob hμ
  have hb := pow_pos (mb_pos hμ) h
  have hv0 := hu.trans huv
  have hu1 := huv.le.trans hv
  filter_upwards [fixed_rank hμ he hne hf huv hv h] with m hm
  rw [← Real.log_pow, ← Real.log_mul hb.ne' (Rk_pos hv0 hv m).ne',
    ← Real.log_mul hb.ne' (Rk_pos hu hu1 m).ne']
  exact ⟨Real.log_le_log (Rk_pos hu hu1 _) hm.1,
    Real.log_le_log (mul_pos hb (Rk_pos hu hu1 m)) hm.2⟩

/-- **Theorem B.** Let `μ` be an ergodic law of the smooth hull that is not complement-invariant
and equals its own Palm derivative, `b` its mean letter. If `W_m = log (R_m(v)/R_m(u))` is tight in
density for one pair `0 < u < v < 1`, then `m⁻¹ log R_m(w) → log b` for all `u ≤ w ≤ v`. -/
theorem theoremB (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (hne : μ.map cpl ≠ μ) (hf : Palm μ = μ)
    (hu : 0 < u) (huv : u < v) (hv : v < 1) (hW : Tight (spread μ u v)) {w : ℝ} (hw : u ≤ w)
    (hw' : w ≤ v) :
    Tendsto (fun m : ℕ => Real.log (Rk μ m w) / m) atTop (𝓝 (Real.log (mb μ))) := by
  have := MX.prob hμ
  have hv0 := hu.trans huv
  have hu1 := (huv.trans hv).le
  have hb := (mb_bounds hμ).1
  have hW' : Tight fun m => Real.log (Rk μ m v) - Real.log (Rk μ m u) := by
    rwa [show (fun m => Real.log (Rk μ m v) - Real.log (Rk μ m u)) = spread μ u v from
      funext fun m => (spread_eq hu hu1 hv0 hv.le m).symm]
  obtain ⟨h1, h2⟩ := rate_of_tight (β := Real.log (mb μ)) (log_Rk_mono hu hu1)
    (log_Rk_mono hv0 hv.le) (log_Rk_succ hu hu1) (log_Rk_succ hv0 hv.le)
    (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith))
    (fun h => (log_fixed_rank hμ he hne hf hu huv hv.le h).mono fun _ hm => hm.1)
    (fun h => (log_fixed_rank hμ he hne hf hu huv hv.le h).mono fun _ hm => hm.2) hW'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun m => ?_) fun m => ?_
  · exact div_le_div_of_nonneg_right (Real.log_le_log (Rk_pos hu hu1 m)
      (rank_mono_mass (sum_pm m) hw (hw'.trans hv.le))) (Nat.cast_nonneg m)
  · exact div_le_div_of_nonneg_right (Real.log_le_log (Rk_pos (hu.trans_le hw) (hw'.trans hv.le) m)
      (rank_mono_mass (sum_pm m) hw' hv.le)) (Nat.cast_nonneg m)

/-- **Theorem B, collisions.** Under the same hypotheses the collision probability of `n`-letter
words is not `O(n⁻ˢ)` for any `s > 1`. -/
theorem theoremB_collision (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (hne : μ.map cpl ≠ μ)
    (hf : Palm μ = μ) (hu : 0 < u) (huv : u < v) (hv : v < 1) (hW : Tight (spread μ u v)) {s : ℝ}
    (hs : 1 < s) : ¬ (collision μ) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-s) := by
  intro hO
  set β := Real.log (mb μ) with hβd
  have hβ : 0 < β := Real.log_pos (by linarith [(mb_bounds hμ).1])
  have hs0 : 0 < s := by linarith
  have e : s * (β * (1 + s) / (2 * s)) = β * (1 + s) / 2 := by field_simp
  obtain ⟨K, hK⟩ := rank_growth hμ hf hs0 hu (huv.trans hv).le hO
    (γ := β * (1 + s) / (2 * s)) (by positivity)
    (by rw [← hβd, div_lt_iff₀ (by positivity)]; nlinarith)
  rw [e] at hK
  have h1 := theoremB hμ he hne hf hu huv hv hW le_rfl huv.le
  have h2 : Tendsto (fun m : ℕ => β * (1 + s) / 2 - K / m) atTop (𝓝 (β * (1 + s) / 2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  rw [sub_zero] at h2
  have h3 := le_of_tendsto_of_tendsto h2 h1 (by
    filter_upwards [hK, eventually_gt_atTop 0] with m hm hm0
    have hm1 : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [le_div_iff₀ hm1, sub_mul, div_mul_cancel₀ _ hm1.ne']; exact hm)
  rw [← hβd] at h3
  nlinarith

/-- **(7).** Without tightness: if the collision probability is `O(n⁻ˢ)`, then for every pair
`0 < u < v < 1` and every `C` the set `{m | W_m > C}` has lower density at least
`(s - 1) log b / (log 3 - log b)`. -/
theorem theoremB_quantitative (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (hne : μ.map cpl ≠ μ)
    (hf : Palm μ = μ) (hu : 0 < u) (huv : u < v) (hv : v < 1) {s : ℝ} (hs : 0 < s)
    (hO : (collision μ) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-s)) (C : ℝ) :
    (s - 1) * Real.log (mb μ) / (Real.log 3 - Real.log (mb μ)) ≤
      liminf (fun M : ℕ => bad (spread μ u v) C M / M) atTop := by
  have := MX.prob hμ
  have hu1 := (huv.trans hv).le
  have hb := mb_bounds hμ
  refine density_of_growth (r := fun m => Real.log (Rk μ m u)) (log_Rk_mono hu hu1)
    (log_Rk_succ hu hu1) (Real.log_pos (by linarith))
    (Real.log_lt_log (by linarith) (by linarith)) (fun h => ?_)
    (fun γ hγ hγ0 => rank_growth hμ hf hs hu hu1 hO hγ0 hγ) C
  filter_upwards [log_fixed_rank hμ he hne hf hu huv hv.le h] with m hm
  rw [spread_eq hu hu1 (hu.trans huv) hv.le]
  linarith [hm.1]

end Final

end TZ
end Kol
