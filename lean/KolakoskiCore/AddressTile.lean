/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.TileZ
import Foundations.Dynamics.Ergodic.MeanErgodicL1
import Foundations.Dynamics.Ergodic.MutuallySingular
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# Address laws of invariant measures on smooth words

* `boundary_le` (Lemma 2.3 of `address-spectrum`): a level-`m` boundary lies within `R` of the
  origin with probability at most `(2R+1)(3/4)^m`; `ae_exhaust`: the tiles exhaust `ℤ` almost
  surely; `eq_or_cpl_of_addr`: then the infinite address determines the word up to complement.
* `integral_tileAvg_mul`: mass transport inside tiles.
* `tendsto_tm`: the tile averages of the letter converge in `L¹` to the mean letter.
* `tendsto_em`: for an ergodic measure that is not complement-invariant, the address determines the
  letter of the origin up to an error of measure tending to `0`.
-/

namespace Kol
namespace TZ

open TT Set MeasureTheory Filter Topology
open OM (cpl)
open scoped ENNReal

/-! ### Measurability -/

lemma measurable_st : Measurable st :=
  measurable_two (fun q => if q.1 = q.2 then (-1 : ℤ) else 0) (-1) 0

lemma measurable_hd : Measurable hd :=
  measurable_pi_iff.mpr fun k => measurable_at (F := fun p x => x (k + p))
    (fun _ => measurable_pi_apply _) measurable_st

lemma measurable_DD : Measurable DD := measurable_Dz.comp measurable_hd

lemma measurable_dig : Measurable dig := by
  have : Measurable fun x : ℤ → Bool => (x (-1), x 0, x 1) :=
    (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  exact (measurable_of_countable fun q : Bool × Bool × Bool =>
    if q.1 = q.2.1 then (2 : Fin 3) else if q.2.1 = q.2.2 then 1 else 0).comp this

lemma measurable_addr (m : ℕ) : Measurable (addr m) :=
  measurable_pi_iff.mpr fun i => measurable_dig.comp (measurable_DD.iterate i)

lemma measurable_tl (m : ℕ) : Measurable (tl m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih => exact measurable_st.add (measurable_at (F := fun p x => rs (hd x) p)
      (fun p => (measurable_rs p).comp measurable_hd) (ih.comp measurable_DD))

lemma measurable_th (m : ℕ) : Measurable (th m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih => exact measurable_st.add (measurable_at (F := fun p x => rs (hd x) p)
      (fun p => (measurable_rs p).comp measurable_hd) (ih.comp measurable_DD))

lemma measurable_cpl : Measurable cpl :=
  measurable_pi_iff.mpr fun k => (measurable_of_countable Bool.not).comp (measurable_pi_apply k)

/-! ### Invariant laws -/

variable {μ : Measure (ℤ → Bool)}

lemma mp_zsh (hμ : μ ∈ MX) (z : ℤ) : MeasurePreserving (zsh z) μ μ := by
  have hn : ∀ n : ℕ, MeasurePreserving (zsh n) μ μ := fun n => by
    rw [← zsh_one_iterate]; exact hμ.2.1.iterate n
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · exact hn n
  · refine ⟨measurable_zsh _, ?_⟩
    conv_lhs => rw [← (hn n).map_eq]
    rw [Measure.map_map (measurable_zsh _) (measurable_zsh _)]
    have : zsh (-(n : ℤ)) ∘ zsh n = id := by funext x; simp [zsh_zsh]
    rw [this, Measure.map_id]

lemma ae_Xs (hμ : μ ∈ MX) : ∀ᵐ x ∂μ, x ∈ Xs := hμ.2.2

/-- The mean letter `b = E[A]`. -/
noncomputable def mb (μ : Measure (ℤ → Bool)) : ℝ := 1 + freq μ

lemma letter_union (hμ : μ ∈ MX) (c : Bool) : 1 ≤ 3 * μ.real {x | x 0 = c} := by
  have := MX.prob hμ
  have hS : MeasurableSet {x : ℤ → Bool | x 0 = c} := measurableSet_two (fun a _ => a = c) 0 0
  have h1 : ∀ n : ℕ, μ.real (zsh n ⁻¹' {x | x 0 = c}) = μ.real {x | x 0 = c} := fun n => by
    rw [measureReal_def, MX.preimage hμ hS]; rfl
  have h2 : (1 : ℝ) = μ.real (zsh ((0 : ℕ) : ℤ) ⁻¹' {x | x 0 = c} ∪
      zsh ((1 : ℕ) : ℤ) ⁻¹' {x | x 0 = c} ∪ zsh ((2 : ℕ) : ℤ) ⁻¹' {x | x 0 = c}) := by
    rw [← probReal_univ (μ := μ)]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    have := noTri_of_mem_Xs hx 0
    change (x (0 + ((0 : ℕ) : ℤ)) = c ∨ x (0 + ((1 : ℕ) : ℤ)) = c) ∨ x (0 + ((2 : ℕ) : ℤ)) = c
    push_cast
    revert this
    rw [show (0 : ℤ) + 1 = 1 by ring, show (0 : ℤ) + 2 = 2 by ring]
    generalize x 0 = a; generalize x 1 = a'; generalize x 2 = a''
    cases a <;> cases a' <;> cases a'' <;> cases c <;> simp
  have h3 := measureReal_union_le (μ := μ) (zsh ((0 : ℕ) : ℤ) ⁻¹' {x | x 0 = c} ∪
      zsh ((1 : ℕ) : ℤ) ⁻¹' {x | x 0 = c}) (zsh ((2 : ℕ) : ℤ) ⁻¹' {x | x 0 = c})
  have h4 := measureReal_union_le (μ := μ) (zsh ((0 : ℕ) : ℤ) ⁻¹' {x | x 0 = c})
    (zsh ((1 : ℕ) : ℤ) ⁻¹' {x | x 0 = c})
  rw [h1, h1] at h4; rw [h1] at h3
  linarith

lemma freq_add (hμ : μ ∈ MX) : freq μ + μ.real {x | x 0 = false} = 1 := by
  have := MX.prob hμ
  have hS : MeasurableSet {x : ℤ → Bool | x 0 = true} := measurableSet_two (fun a _ => a = true) 0 0
  rw [← probReal_univ (μ := μ), ← measureReal_add_measureReal_compl hS, freq]
  congr 2; ext x; simp

/-- `4/3 ≤ b ≤ 5/3`. -/
lemma mb_bounds (hμ : μ ∈ MX) : 4 / 3 ≤ mb μ ∧ mb μ ≤ 5 / 3 := by
  have h1 := letter_union hμ true
  have h2 := letter_union hμ false
  have h3 := freq_add hμ
  change 1 ≤ 3 * freq μ at h1
  unfold mb; constructor <;> linarith

lemma Bs_real (hμ : μ ∈ MX) : μ.real Bs = (mb (Palm μ))⁻¹ :=
  eq_inv_of_mul_eq_one_left (MX.kac_real hμ)

lemma Aset_le (hμ : μ ∈ MX) (m : ℕ) : μ.real (Aset m) ≤ (3 / 4) ^ m := by
  rw [MX.Aset_real hμ]
  refine (Finset.prod_le_prod₀ (g := fun _ => (3 / 4 : ℝ)) (fun i _ => measureReal_nonneg)
    fun i _ => ?_).trans (by rw [Finset.prod_const, Finset.card_range])
  rw [Bs_real (MX.iterate_palm hμ i)]
  have := (mb_bounds (MX.palm_mem (MX.iterate_palm hμ i))).1
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- **Lemma 2.3 of `address-spectrum`, quantitative part.** -/
theorem boundary_le (hμ : μ ∈ MX) (m R : ℕ) :
    μ.real {x | ∃ z : ℤ, |z| ≤ R ∧ zsh z x ∈ Aset m} ≤ (2 * R + 1) * (3 / 4) ^ m := by
  have := MX.prob hμ
  have h : {x : ℤ → Bool | ∃ z : ℤ, |z| ≤ R ∧ zsh z x ∈ Aset m} =
      ⋃ z ∈ Finset.Icc (-(R : ℤ)) R, zsh z ⁻¹' Aset m := by
    ext x; simp [abs_le]
  rw [h]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h1 : ∀ z : ℤ, μ.real (zsh z ⁻¹' Aset m) = μ.real (Aset m) := fun z => by
    rw [measureReal_def, (mp_zsh hμ z).measure_preimage (measurableSet_Aset m).nullMeasurableSet]
    rfl
  simp only [h1, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  rw [show (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℝ) = 2 * R + 1 by
    rw [show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]; push_cast; ring]
  exact mul_le_mul_of_nonneg_left (Aset_le hμ m) (by positivity)

/-- The tile of depth `m` does not reach `R` on both sides. -/
def Short (m R : ℕ) : Set (ℤ → Bool) := {x | -(R : ℤ) < tl m x ∨ th m x < R}

lemma measurableSet_Short (m R : ℕ) : MeasurableSet (Short m R) :=
  (measurableSet_lt measurable_const (measurable_tl m)).union
    (measurableSet_lt (measurable_th m) measurable_const)

lemma short_le (hμ : μ ∈ MX) (m R : ℕ) : μ.real (Short m R) ≤ (2 * R + 1) * (3 / 4) ^ m := by
  have := MX.prob hμ
  refine le_trans ?_ (boundary_le hμ m R)
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_Xs hμ] with x hx h
  have h1 := tl_nonpos m hx
  have h2 := th_pos m hx
  rcases h with h | h
  · exact ⟨tl m x, by rw [abs_le]; omega, (ends_mem_Aset m hx).1⟩
  · exact ⟨th m x, by rw [abs_le]; omega, (ends_mem_Aset m hx).2⟩

lemma tendsto_short (hμ : μ ∈ MX) (R : ℕ) :
    Tendsto (fun m => μ.real (Short m R)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => short_le hμ m R) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
    (by norm_num)).const_mul (2 * (R : ℝ) + 1)

/-- **Lemma 2.3, exhaustion.** Almost surely the nested tiles exhaust both directions. -/
theorem ae_exhaust (hμ : μ ∈ MX) :
    ∀ᵐ x ∂μ, ∀ R : ℕ, ∃ m, tl m x ≤ -(R : ℤ) ∧ (R : ℤ) ≤ th m x := by
  have := MX.prob hμ
  rw [ae_all_iff]; intro R
  have h0 : μ (⋂ m, Short m R) = 0 := by
    have : μ.real (⋂ m, Short m R) ≤ 0 :=
      ge_of_tendsto' (tendsto_short hμ R) fun m => measureReal_mono (iInter_subset _ m)
    exact (measureReal_eq_zero_iff).mp (le_antisymm this measureReal_nonneg)
  refine measure_mono_null (fun x hx => ?_) h0
  simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_and, not_le] at hx
  refine mem_iInter.mpr fun m => ?_
  by_cases h : tl m x ≤ -(R : ℤ)
  · exact Or.inr (hx m h)
  · exact Or.inl (not_le.mp h)

/-- On an exhausted word, the infinite address determines the word up to complement. -/
theorem eq_or_cpl_of_addr {x y : ℤ → Bool} (hx : x ∈ Xs) (hy : y ∈ Xs)
    (hex : ∀ R : ℕ, ∃ m, tl m x ≤ -(R : ℤ) ∧ (R : ℤ) ≤ th m x)
    (h : ∀ m, addr m x = addr m y) : y = x ∨ y = cpl x := by
  have key : ∀ z, (x z ^^ x 0) = (y z ^^ y 0) := fun z => by
    obtain ⟨m, h1, h2⟩ := hex (z.natAbs + 1)
    have a1 := le_abs_self z
    have a2 := neg_abs_le z
    exact (addr_eq m hx hy (h m)).2.2 z (by push_cast at h1; omega) (by push_cast at h2; omega)
  by_cases h0 : y 0 = x 0
  · left; funext z; have := key z; rw [h0] at this; exact ((Bool.xor_left_inj).mp this).symm
  · right; funext z; have := key z; revert this h0
    change _ → _ → y z = !(x z)
    cases x z <;> cases y z <;> cases x 0 <;> cases y 0 <;> simp

/-! ### Mass transport inside tiles -/

/-- Length of the tile. -/
def ln (m : ℕ) (x : ℤ → Bool) : ℝ := ((th m x - tl m x : ℤ) : ℝ)

/-- Average of `φ` over the sites of the tile of the origin. -/
noncomputable def tileAvg (m : ℕ) (φ : (ℤ → Bool) → ℝ) (x : ℤ → Bool) : ℝ :=
  (∑ z ∈ Finset.Ico (tl m x) (th m x), φ (zsh z x)) / ln m x

lemma ln_pos (m : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) : 0 < ln m x := by
  have := tl_nonpos_th_pos m hx
  unfold ln; exact_mod_cast (by omega : 0 < th m x - tl m x)

lemma card_tile (m : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) :
    ((Finset.Ico (tl m x) (th m x)).card : ℝ) = ln m x := by
  have := tl_nonpos_th_pos m hx
  rw [Int.card_Ico, ln]; exact_mod_cast (Int.toNat_of_nonneg (by omega))

lemma measurable_ln (m : ℕ) : Measurable (ln m) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp ((measurable_th m).sub (measurable_tl m))

lemma ln_zsh (m : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) {z : ℤ} (hz : tl m x ≤ z ∧ z < th m x) :
    ln m (zsh z x) = ln m x := by
  obtain ⟨h1, h2⟩ := tile_zsh m hx hz
  rw [ln, ln, h1, h2]; congr 1; ring

/-- The part of the transport sent by the site `-z`. -/
noncomputable def tr (m : ℕ) (φ g : (ℤ → Bool) → ℝ) (z : ℤ) (y : ℤ → Bool) : ℝ :=
  {y | tl m y ≤ -z ∧ -z < th m y}.indicator (fun y => φ y * g y / ln m y) y

lemma measurable_tr (m : ℕ) {φ g : (ℤ → Bool) → ℝ} (hφ : Measurable φ) (hg : Measurable g)
    (z : ℤ) : Measurable (tr m φ g z) :=
  ((hφ.mul hg).div (measurable_ln m)).indicator
    ((measurableSet_le (measurable_tl m) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_th m)))

lemma tileAvg_mul_eq (m : ℕ) {φ g : (ℤ → Bool) → ℝ} {x : ℤ → Bool} (hx : x ∈ Xs)
    (hgt : ∀ z, tl m x ≤ z → z < th m x → g (zsh z x) = g x) :
    tileAvg m φ x * g x = ∑ z ∈ Finset.Ico (-(2 ^ m : ℤ)) (2 ^ m), tr m φ g z (zsh z x) := by
  have hb := tile_bounds m hx
  have hsub : Finset.Ico (tl m x) (th m x) ⊆ Finset.Ico (-(2 ^ m : ℤ)) (2 ^ m) :=
    Finset.Ico_subset_Ico hb.1.le hb.2
  rw [tileAvg, Finset.sum_div, Finset.sum_mul, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [Finset.mem_Ico] at hz
    rw [tr, indicator_of_mem ((mem_tile_zsh_neg m hx z).mpr hz), hgt z hz.1 hz.2, ln_zsh m hx hz]
    ring
  · intro z _ hz
    rw [Finset.mem_Ico] at hz
    exact indicator_of_notMem (fun h => hz ((mem_tile_zsh_neg m hx z).mp h)) _

lemma sum_tr (m : ℕ) {φ g : (ℤ → Bool) → ℝ} {y : ℤ → Bool} (hy : y ∈ Xs) :
    ∑ z ∈ Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m), tr m φ g z y = φ y * g y := by
  have hb := tile_bounds m hy
  have h1 : ∀ z, tr m φ g z y =
      if z ∈ (Finset.Ico (tl m y) (th m y)).image Neg.neg then φ y * g y / ln m y else 0 := by
    intro z
    by_cases h : tl m y ≤ -z ∧ -z < th m y
    · rw [tr, indicator_of_mem h, ite_eq_left]
      exact Finset.mem_image.mpr ⟨-z, Finset.mem_Ico.mpr h, neg_neg z⟩
    · rw [tr, indicator_of_notMem h, ite_eq_right]
      intro h2; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg] at h; exact h (Finset.mem_Ico.mp hw)
  simp only [h1]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr, Finset.sum_const,
    Finset.card_image_of_injective _ neg_injective, nsmul_eq_mul, card_tile m hy]
  · field_simp [(ln_pos m hy).ne']
  · intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Ico] at hw; rw [Finset.mem_Icc]; omega

lemma one_le_ln (m : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) : 1 ≤ ln m x := by
  have := tl_nonpos_th_pos m hx
  unfold ln; exact_mod_cast (by omega : 1 ≤ th m x - tl m x)

/-- **Mass transport.** Against functions constant on tiles, `φ` can be replaced by its tile
average. -/
theorem integral_tileAvg_mul (hμ : μ ∈ MX) (m : ℕ) {φ g : (ℤ → Bool) → ℝ} (hφ : Measurable φ)
    (hg : Measurable g) {M N : ℝ} (hM : ∀ x, |φ x| ≤ M) (hN : ∀ x, |g x| ≤ N)
    (hgt : ∀ x ∈ Xs, ∀ z, tl m x ≤ z → z < th m x → g (zsh z x) = g x) :
    ∫ x, tileAvg m φ x * g x ∂μ = ∫ x, φ x * g x ∂μ := by
  have := MX.prob hμ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => true)
  have hint : ∀ z, Integrable (tr m φ g z) μ := fun z => by
    refine Integrable.of_bound (measurable_tr m hφ hg z).aestronglyMeasurable (M * N) ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN x)
    rw [tr]
    by_cases h : x ∈ {y | tl m y ≤ -z ∧ -z < th m y}
    · rw [indicator_of_mem h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (ln_pos m hx)]
      refine (div_le_self (by positivity) (one_le_ln m hx)).trans ?_
      exact mul_le_mul (hM x) (hN x) (abs_nonneg _) hM0
    · rw [indicator_of_notMem h, norm_zero]; positivity
  have hint' : ∀ z, Integrable (fun x => tr m φ g z (zsh z x)) μ := fun z =>
    (mp_zsh hμ z).integrable_comp_of_integrable (hint z)
  have hz : ∀ z, ∫ x, tr m φ g z (zsh z x) ∂μ = ∫ x, tr m φ g z x ∂μ := fun z => by
    rw [← integral_map (measurable_zsh z).aemeasurable
      (measurable_tr m hφ hg z).aestronglyMeasurable, (mp_zsh hμ z).map_eq]
  have e1 : ∫ x, tileAvg m φ x * g x ∂μ =
      ∑ z ∈ Finset.Icc (-(2 ^ m : ℤ)) (2 ^ m), ∫ x, tr m φ g z (zsh z x) ∂μ := by
    rw [← integral_finsetSum _ fun z _ => hint' z]
    refine integral_congr_ae ?_
    filter_upwards [ae_Xs hμ] with x hx
    have hb := tile_bounds m hx
    rw [tileAvg_mul_eq m hx (hgt x hx)]
    refine Finset.sum_subset (Finset.Ico_subset_Icc_self) fun z hz1 hz2 => ?_
    refine indicator_of_notMem (fun h => hz2 ?_) _
    have := (mem_tile_zsh_neg m hx z).mp h
    rw [Finset.mem_Icc] at hz1; rw [Finset.mem_Ico]; omega
  rw [e1, Finset.sum_congr rfl fun z _ => hz z, ← integral_finsetSum _ fun z _ => hint z]
  refine integral_congr_ae ?_
  filter_upwards [ae_Xs hμ] with x hx
  exact sum_tr m hx

/-! ### Address probabilities -/

/-- Probability `p_u` of the unlabelled address `u`. -/
noncomputable def pm (μ : Measure (ℤ → Bool)) (m : ℕ) (u : Fin m → Fin 3) : ℝ :=
  μ.real {x | addr m x = u}

/-- Probability `p_{u,a}` of the address `u` together with the letter `a` of the site. -/
noncomputable def pl (μ : Measure (ℤ → Bool)) (m : ℕ) (u : Fin m → Fin 3) (c : Bool) : ℝ :=
  μ.real {x | addr m x = u ∧ x 0 = c}

lemma measurableSet_addr (m : ℕ) (u : Fin m → Fin 3) :
    MeasurableSet {x : ℤ → Bool | addr m x = u} := measurable_addr m (measurableSet_singleton u)

lemma measurableSet_letter (c : Bool) : MeasurableSet {x : ℤ → Bool | x 0 = c} :=
  measurableSet_two (fun a _ => a = c) 0 0

lemma pm_eq [IsFiniteMeasure μ] (m : ℕ) (u : Fin m → Fin 3) :
    pm μ m u = pl μ m u false + pl μ m u true := by
  rw [pm, ← measureReal_inter_add_sdiff (measurableSet_letter false)]
  unfold pl; congr 2; ext x
  simp

lemma pl_nonneg (m : ℕ) (u : Fin m → Fin 3) (c : Bool) : 0 ≤ pl μ m u c := measureReal_nonneg
lemma pm_nonneg (m : ℕ) (u : Fin m → Fin 3) : 0 ≤ pm μ m u := measureReal_nonneg

/-- The address probability is constant along a tile. -/
lemma pm_addr_zsh (hμ : μ ∈ MX) (m : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) {z : ℤ}
    (hz : tl m x ≤ z ∧ z < th m x) : pm μ m (addr m (zsh z x)) = pm μ m (addr m x) := by
  have := MX.prob hμ
  have key : ∀ {x : ℤ → Bool}, x ∈ Xs → ∀ {z : ℤ}, (tl m x ≤ z ∧ z < th m x) →
      pm μ m (addr m x) ≤ pm μ m (addr m (zsh z x)) := fun {x} hx {z} hz => by
    unfold pm
    rw [measureReal_def, measureReal_def, ← (mp_zsh hμ z).measure_preimage
      (measurableSet_addr m (addr m (zsh z x))).nullMeasurableSet]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs hμ] with y hy h
    exact (addr_zsh m hx hy h.symm hz).symm
  refine le_antisymm ?_ (key hx hz)
  have := key (zsh_mem_Xs hx z) ((mem_tile_zsh_neg m hx z).mpr hz)
  simpa [zsh_zsh] using this

/-! ### Tile averages converge to the mean -/

/-- The letter at the origin as a number. -/
def lt (x : ℤ → Bool) : ℝ := (val (x 0) : ℝ)

lemma measurable_lt : Measurable lt :=
  (measurable_of_countable (fun c : Bool => (val c : ℝ))).comp (measurable_pi_apply 0)

lemma lt_eq (x : ℤ → Bool) : lt x = 1 + {x : ℤ → Bool | x 0 = true}.indicator (fun _ => (1 : ℝ)) x := by
  by_cases h : x 0 = true
  · rw [indicator_of_mem (by exact h)]; norm_num [lt, h, val]
  · rw [indicator_of_notMem (by exact h)]; simp at h; norm_num [lt, h, val]

lemma lt_bounds (x : ℤ → Bool) : 1 ≤ lt x ∧ lt x ≤ 2 := by
  unfold lt; cases x 0 <;> norm_num [val]

lemma integral_lt (hμ : μ ∈ MX) : ∫ x, lt x ∂μ = mb μ := by
  have := MX.prob hμ
  simp only [lt_eq]
  rw [integral_add (integrable_const _)
    ((integrable_const _).indicator (measurableSet_letter true)),
    integral_indicator (measurableSet_letter true)]
  simp [mb, freq]

/-- `t_m = E|B_m - b|`, with `B_m` the average letter of the tile. -/
noncomputable def tm (μ : Measure (ℤ → Bool)) (m : ℕ) : ℝ := ∫ x, |tileAvg m lt x - mb μ| ∂μ

lemma sum_shift_sub (s : ℤ → ℝ) (hs : ∀ z, |s z| ≤ 1) (l h : ℤ) (hlh : l ≤ h) (i : ℕ) :
    |∑ z ∈ Finset.Ico l h, s (z + i) - ∑ z ∈ Finset.Ico l h, s z| ≤ 2 * i := by
  have tele : ∀ f : ℤ → ℝ, ∑ z ∈ Finset.Ico l h, f (z + 1) - ∑ z ∈ Finset.Ico l h, f z =
      f h - f l := by
    intro f
    induction h, hlh using Int.leInduction with
    | base => simp
    | succ n hn ih =>
      have e : ∀ g : ℤ → ℝ, ∑ z ∈ Finset.Ico l (n + 1), g z = ∑ z ∈ Finset.Ico l n, g z + g n :=
        fun g => by
          rw [← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.sum_insert (by simp), add_comm]
      rw [e, e]; linarith
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := tele fun z => s (z + i)
    have h2 : ∀ z : ℤ, s (z + ((i + 1 : ℕ) : ℤ)) = s (z + 1 + i) := fun z => by
      congr 1; push_cast; ring
    simp only [h2]
    have h3 := abs_le.mp (hs (h + i))
    have h4 := abs_le.mp (hs (l + i))
    have h5 := abs_le.mp ih
    rw [abs_le]; push_cast; constructor <;> linarith

lemma tileAvg_abs_le (m : ℕ) {φ : (ℤ → Bool) → ℝ} {M : ℝ} (hM : ∀ x, |φ x| ≤ M) {x : ℤ → Bool}
    (hx : x ∈ Xs) : |tileAvg m φ x| ≤ M := by
  rw [tileAvg, abs_div, abs_of_pos (ln_pos m hx), div_le_iff₀ (ln_pos m hx)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun z _ => hM (zsh z x)).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_tile m hx, mul_comm]

lemma measurable_tileAvg (m : ℕ) {φ : (ℤ → Bool) → ℝ} (hφ : Measurable φ) :
    Measurable (tileAvg m φ) := by
  have h : Measurable fun x => ∑ z ∈ Finset.Ico (tl m x) (th m x), φ (zsh z x) := by
    have : Measurable fun q : (ℤ → Bool) × (ℤ × ℤ) => ∑ z ∈ Finset.Ico q.2.1 q.2.2, φ (zsh z q.1) :=
      measurable_from_prod_countable_left fun p =>
        Finset.measurable_fun_sum (Finset.Ico p.1 p.2) fun z _ => hφ.comp (measurable_zsh z)
    exact this.comp (measurable_id.prodMk ((measurable_tl m).prodMk (measurable_th m)))
  exact h.div (measurable_ln m)

/-- Replacing `a` by its average over `K` consecutive sites changes a tile average by at most
`2K / L`. -/
lemma tileAvg_birkhoff (m : ℕ) {a : (ℤ → Bool) → ℝ} (ha : ∀ x, |a x| ≤ 1) {x : ℤ → Bool}
    (hx : x ∈ Xs) {K : ℕ} (hK : 0 < K) :
    |tileAvg m a x| ≤ tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x +
      2 * K / ln m x := by
  have hL := ln_pos m hx
  have hlh : tl m x ≤ th m x := by have := tl_nonpos_th_pos m hx; omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set T := Finset.Ico (tl m x) (th m x) with hT
  have hb : ∀ y, birkhoffAverage ℝ (zsh 1) a K y = (∑ i ∈ Finset.range K, a (zsh i y)) / K := by
    intro y; simp only [birkhoffAverage, birkhoffSum, zsh_one_iterate, smul_eq_mul]
    rw [div_eq_inv_mul]
  have h1 : |K * ∑ z ∈ T, a (zsh z x) - ∑ i ∈ Finset.range K, ∑ z ∈ T, a (zsh (z + i) x)| ≤
      K * (2 * K) := by
    have : (K : ℝ) * ∑ z ∈ T, a (zsh z x) = ∑ _i ∈ Finset.range K, ∑ z ∈ T, a (zsh z x) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (2 * K : ℝ)) fun i hi => ?_).trans (by simp)
    rw [abs_sub_comm]
    refine (sum_shift_sub (fun z => a (zsh z x)) (fun z => ha _) _ _ hlh i).trans ?_
    have : (i : ℝ) ≤ K := by exact_mod_cast (Finset.mem_range.mp hi).le
    linarith
  have h2 : ∑ i ∈ Finset.range K, ∑ z ∈ T, a (zsh (z + i) x) =
      K * ∑ z ∈ T, birkhoffAverage ℝ (zsh 1) a K (zsh z x) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hb, mul_div_cancel₀ _ hK'.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsh_zsh]; congr 2; ring
  rw [h2, ← mul_sub, abs_mul, abs_of_pos hK'] at h1
  have h3 := le_of_mul_le_mul_left h1 hK'
  have h4 : |∑ z ∈ T, a (zsh z x)| ≤
      ∑ z ∈ T, |birkhoffAverage ℝ (zsh 1) a K (zsh z x)| + 2 * K := by
    have := abs_sub_abs_le_abs_sub (∑ z ∈ T, a (zsh z x))
      (∑ z ∈ T, birkhoffAverage ℝ (zsh 1) a K (zsh z x))
    have := Finset.abs_sum_le_sum_abs (fun z => birkhoffAverage ℝ (zsh 1) a K (zsh z x)) T
    linarith
  rw [tileAvg, abs_div, abs_of_pos hL, tileAvg, ← add_div]
  exact div_le_div_of_nonneg_right h4 hL.le

lemma tileAvg_sub_const (m : ℕ) (φ : (ℤ → Bool) → ℝ) (c : ℝ) {x : ℤ → Bool} (hx : x ∈ Xs) :
    tileAvg m (fun y => φ y - c) x = tileAvg m φ x - c := by
  have hL := ln_pos m hx
  rw [tileAvg, tileAvg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_tile m hx]
  field_simp

/-- **Size bias vanishes**: `t_m → 0`. -/
theorem tendsto_tm (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) : Tendsto (tm μ) atTop (𝓝 0) := by
  have := MX.prob hμ
  set a : (ℤ → Bool) → ℝ := fun x => lt x - mb μ with ha
  have ham : Measurable a := measurable_lt.sub_const _
  have hb := mb_bounds hμ
  have ha1 : ∀ x, |a x| ≤ 1 := fun x => by
    have := lt_bounds x; rw [abs_le]; constructor <;> simp only [ha] <;> linarith
  have hLp : MemLp a 2 μ := MemLp.of_bound ham.aestronglyMeasurable 1 (ae_of_all _ ha1)
  have ha0 : ∫ x, a x ∂μ = 0 := by
    have hi : Integrable lt μ := Integrable.of_bound measurable_lt.aestronglyMeasurable 2
      (ae_of_all _ fun x => by
        have := lt_bounds x; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    rw [integral_sub hi (integrable_const _), integral_lt hμ]; simp
  have hF := he.tendsto_integral_abs_birkhoffAverage_sub hLp
  rw [ha0] at hF; simp only [sub_zero] at hF
  have hBm : ∀ K, Measurable (birkhoffAverage ℝ (zsh 1) a K) := fun K => by
    have : birkhoffAverage ℝ (zsh 1) a K =
        fun y => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, a (zsh i y) := by
      funext y; simp only [birkhoffAverage, birkhoffSum, zsh_one_iterate, smul_eq_mul]
    rw [this]
    exact (Finset.measurable_fun_sum _ fun i _ => ham.comp (measurable_zsh _)).const_mul _
  have hB1 : ∀ K y, |birkhoffAverage ℝ (zsh 1) a K y| ≤ 1 := fun K y => by
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [inv_mul_le_iff₀ (by exact_mod_cast hK), mul_one]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (Finset.sum_le_sum fun i _ => ha1 _).trans (by simp)
  -- the bound for fixed `K` and `R`
  have key : ∀ m K R : ℕ, 0 < K → 0 < R → tm μ m ≤
      ∫ x, |birkhoffAverage ℝ (zsh 1) a K x| ∂μ + 2 * K / R + μ.real (Short m R) := by
    intro m K R hK hR
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have hψ : Measurable fun y => |birkhoffAverage ℝ (zsh 1) a K y| :=
      continuous_abs.measurable.comp (hBm K)
    have hψ1 : ∀ y, |(|birkhoffAverage ℝ (zsh 1) a K y|)| ≤ 1 := fun y => by
      rw [abs_abs]; exact hB1 K y
    have mt := integral_tileAvg_mul hμ m hψ (g := fun _ => 1) measurable_const hψ1
      (N := 1) (by simp) (fun _ _ _ _ _ => rfl)
    simp only [mul_one] at mt
    have i1 : Integrable (tileAvg m fun y => |birkhoffAverage ℝ (zsh 1) a K y|) μ :=
      Integrable.of_bound (measurable_tileAvg m hψ).aestronglyMeasurable 1
        (by filter_upwards [ae_Xs hμ] with x hx using tileAvg_abs_le m hψ1 hx)
    have i3 : Integrable ((Short m R).indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const _).indicator (measurableSet_Short m R)
    have i0 : Integrable (fun x => |tileAvg m lt x - mb μ|) μ :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((measurable_tileAvg m measurable_lt).sub_const _)).aestronglyMeasurable 1
        (by
          filter_upwards [ae_Xs hμ] with x hx
          rw [Real.norm_eq_abs, abs_abs, ← tileAvg_sub_const m lt _ hx]
          exact tileAvg_abs_le m ha1 hx)
    calc tm μ m ≤ ∫ x, (tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x + 2 * K / R +
          (Short m R).indicator (fun _ => (1 : ℝ)) x) ∂μ := by
          refine integral_mono_ae i0 ((i1.add (integrable_const _)).add i3) ?_
          filter_upwards [ae_Xs hμ] with x hx
          have h0 : 0 ≤ tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x :=
            div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (ln_pos m hx).le
          change |tileAvg m lt x - mb μ| ≤ _
          rw [← tileAvg_sub_const m lt _ hx]
          by_cases hs : x ∈ Short m R
          · rw [indicator_of_mem hs]
            have := tileAvg_abs_le m ha1 hx
            have : (0 : ℝ) ≤ 2 * K / R := by positivity
            linarith
          · rw [indicator_of_notMem hs, add_zero]
            refine (tileAvg_birkhoff m ha1 hx hK).trans (add_le_add_right ?_ _)
            refine div_le_div_of_nonneg_left (by positivity) hR' ?_
            simp only [Short, mem_ofPred_eq, not_or, not_lt] at hs
            unfold ln; exact_mod_cast (by omega : (R : ℤ) ≤ th m x - tl m x)
      _ = _ := by
          rw [integral_add (f := fun x => tileAvg m (fun y => |birkhoffAverage ℝ (zsh 1) a K y|) x +
              2 * K / R) (i1.add (integrable_const _)) i3, integral_add i1 (integrable_const _),
            mt, integral_indicator (measurableSet_Short m R)]
          simp
  have h0 : ∀ m, 0 ≤ tm μ m := fun m => integral_nonneg fun _ => abs_nonneg _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK, hK0⟩ := ((hF.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * K / (ε / 3))
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hR1 : 2 * K / (R : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hR; rw [div_lt_iff₀ hR0]; linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_short hμ R).eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity))
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
  have := key m K R hK0 (by exact_mod_cast hR0)
  have := hM m hm
  linarith

/-! ### Orientation is eventually determined -/

/-- `e_m = Σ_u min(p_{u,1}, p_{u,2})`. -/
noncomputable def em (μ : Measure (ℤ → Bool)) (m : ℕ) : ℝ :=
  ∑ u, min (pl μ m u false) (pl μ m u true)

lemma sum_addr_inter [IsFiniteMeasure μ] (m : ℕ) (T : Set (ℤ → Bool)) :
    ∑ u, μ.real ({x | addr m x = u} ∩ T) = μ.real T := by
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict T) Finset.univ (f := addr m)
    fun u _ => measurableSet_addr m u
  rw [Finset.coe_univ, preimage_univ, measureReal_restrict_apply MeasurableSet.univ,
    univ_inter] at h
  rw [← h]
  exact Finset.sum_congr rfl fun u _ => (measureReal_restrict_apply (measurableSet_addr m u)).symm

lemma cpl_ergodic (he : Ergodic (zsh 1) μ) : Ergodic (zsh 1) (μ.map cpl) :=
  MeasurePreserving.ergodic_of_ergodic_semiconj (g := cpl) ⟨measurable_cpl, rfl⟩ he
    (measurable_zsh 1) fun _ => rfl

/-- **The address determines the orientation in the limit**: `e_m → 0` for an ergodic measure that
is not invariant under complement. -/
theorem tendsto_em (hμ : μ ∈ MX) (he : Ergodic (zsh 1) μ) (hne : μ.map cpl ≠ μ) :
    Tendsto (em μ) atTop (𝓝 0) := by
  have := MX.prob hμ
  obtain ⟨s, hs, hs1, hs2⟩ := he.mutuallySingular_of_ne (cpl_ergodic he) (Ne.symm hne)
  have h0 : ∀ m, 0 ≤ em μ m := fun m =>
    Finset.sum_nonneg fun u _ => le_min (pl_nonneg m u _) (pl_nonneg m u _)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨G, hG, hGε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ + μ.map cpl) (isSetRing_measurableCylinders (α := fun _ : ℤ => Bool))
    ⟨{univ}, countable_singleton _, by
      rw [singleton_subset_iff]
      exact isSetAlgebra_measurableCylinders.univ_mem, by simp⟩
    generateFrom_measurableCylinders.symm hs.compl (ε := ENNReal.ofReal (ε / 3))
    (by simpa using hε)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hG
  set G := cylinder (α := fun _ : ℤ => Bool) I S with hGd
  have hGm : MeasurableSet G := MeasurableSet.cylinder I hS
  rw [add_apply] at hGε
  have g1 : μ.real Gᶜ ≤ ε / 3 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (le_self_add.trans hGε.le))
    calc μ Gᶜ ≤ μ (s ∪ symmDiff G sᶜ) := measure_mono fun x hx => by
          by_cases h : x ∈ s
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h, hx⟩)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hs1, zero_add])
  have g2 : μ.real (cpl ⁻¹' G) ≤ ε / 3 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ (le_add_self.trans hGε.le))
    rw [← Measure.map_apply measurable_cpl hGm]
    calc μ.map cpl G ≤ μ.map cpl (sᶜ ∪ symmDiff G sᶜ) := measure_mono fun x hx => by
          by_cases h : x ∈ sᶜ
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hx, h⟩)
      _ ≤ _ := (measure_union_le _ _).trans (by rw [hs2, zero_add])
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ z ∈ I, |z| < R :=
    ⟨I.sup Int.natAbs + 1, fun z hz => by
      have := Finset.le_sup (f := Int.natAbs) hz
      rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_succ_of_le this⟩
  have key : ∀ m, em μ m ≤ μ.real Gᶜ + μ.real (cpl ⁻¹' G) + μ.real (Short m R) := by
    intro m
    set T := (Gᶜ ∪ cpl ⁻¹' G) ∪ Short m R with hT
    have hTm : MeasurableSet T :=
      (hGm.compl.union (measurable_cpl hGm)).union (measurableSet_Short m R)
    have hone : ∀ u, min (pl μ m u false) (pl μ m u true) ≤ μ.real ({x | addr m x = u} ∩ T) := by
      intro u
      have hdi : (∀ x ∈ Xs, addr m x = u → x 0 = false → x ∈ T) ∨
          (∀ x ∈ Xs, addr m x = u → x 0 = true → x ∈ T) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨x, hx, ax, x0, xT⟩, y, hy, ay, y0, yT⟩ := hcon
        simp only [hT, mem_union, not_or, mem_compl_iff, not_not, mem_preimage, Short,
          mem_ofPred_eq, not_lt] at xT yT
        have hag := (addr_eq m hx hy (ax.trans ay.symm)).2.2
        refine xT.1.2 ?_
        have : cpl x ∈ G ↔ y ∈ G := by
          rw [hGd, mem_cylinder, mem_cylinder]
          have : I.restrict (cpl x) = I.restrict y := by
            funext z
            have h1 := abs_lt.mp (hR z z.2)
            have := hag z (by omega) (by omega)
            rw [x0, y0] at this
            change (!(x z)) = y z
            revert this; cases x z <;> cases y z <;> simp
          rw [this]
        exact this.mpr yT.1.1
      have hle : ∀ c, (∀ x ∈ Xs, addr m x = u → x 0 = c → x ∈ T) →
          pl μ m u c ≤ μ.real ({x | addr m x = u} ∩ T) := fun c hc => by
        rw [pl, measureReal_def, measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [ae_Xs hμ] with x hx h
        exact ⟨h.1, hc x hx h.1 h.2⟩
      rcases hdi with h | h
      · exact (min_le_left _ _).trans (hle _ h)
      · exact (min_le_right _ _).trans (hle _ h)
    calc em μ m ≤ ∑ u, μ.real ({x | addr m x = u} ∩ T) := Finset.sum_le_sum fun u _ => hone u
      _ = μ.real T := sum_addr_inter m T
      _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_short hμ R).eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity))
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
  have := key m
  have := hM m hm
  linarith

end TZ
end Kol
