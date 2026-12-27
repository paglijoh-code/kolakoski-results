/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.CtlLocal
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The self-reader over `{5, 10, 15}`: limit laws

Weak limits of the empirical laws of `X` along intervals `[a k, b k)` that are not short compared
with `b k`: they are shift-invariant, almost every point contains every factor of `X` at both
parities, and there is a measurable parity lock.
-/

namespace Kol
namespace CT
open Finset MeasureTheory Filter Topology BoundedContinuousFunction
open SR (P P_succ P_zero)

/-- `X` seen from the site `t` (constant to the left of the origin of `X`). -/
def view (t : ℕ) : ℤ → ℕ := fun z => X (t + z).toNat

/-- The two-sided shift. -/
def sh (x : ℤ → ℕ) : ℤ → ℕ := fun z => x (z + 1)

/-- `μ` is the weak limit of the laws of `view t`, `t` uniform in `[a k, b k)`. -/
def IsLim (a b : ℕ → ℕ) (μ : Measure (ℤ → ℕ)) : Prop :=
  ∀ f : (ℤ → ℕ) →ᵇ ℝ, Tendsto
    (fun k => (∑ t ∈ Finset.Ico (a k) (b k), f (view t)) / ((b k : ℝ) - a k)) atTop (𝓝 (∫ x, f x ∂μ))

/-- The intervals `[a k, b k)` go to infinity and have length at least `b k / C`. -/
structure Long (C : ℝ) (a b : ℕ → ℕ) : Prop where
  pos : 0 < C
  le : ∀ k, (b k : ℝ) ≤ C * ((b k : ℝ) - a k)
  tends : Tendsto b atTop atTop

/-- Sets decided by the coordinates in `[-R, R]`. -/
def Fin' (R : ℕ) (E : Set (ℤ → ℕ)) : Prop :=
  ∀ x y : ℤ → ℕ, (∀ z : ℤ, z.natAbs ≤ R → x z = y z) → x ∈ E → y ∈ E

lemma Fin'.compl {R E} (h : Fin' R E) : Fin' R Eᶜ :=
  fun x y hxy hx hy => hx (h y x (fun z hz => (hxy z hz).symm) hy)

lemma box_nhds (R : ℕ) (x : ℤ → ℕ) : {y : ℤ → ℕ | ∀ z : ℤ, z.natAbs ≤ R → x z = y z} ∈ 𝓝 x := by
  have : (Set.Icc (-(R : ℤ)) R).pi (fun z => ({x z} : Set ℕ)) ∈ 𝓝 x :=
    set_pi_mem_nhds (Set.finite_Icc _ _) fun z _ => by simp
  refine Filter.mem_of_superset this fun y hy z hz => ?_
  exact (hy z ⟨by omega, by omega⟩).symm

lemma Fin'.isOpen {R E} (h : Fin' R E) : IsOpen E :=
  isOpen_iff_mem_nhds.2 fun x hx => Filter.mem_of_superset (box_nhds R x) fun y hy => h x y hy hx

lemma Fin'.isClopen {R E} (h : Fin' R E) : IsClopen E :=
  ⟨⟨h.compl.isOpen⟩, h.isOpen⟩

section lim
variable {C : ℝ} {a b : ℕ → ℕ} {μ : Measure (ℤ → ℕ)} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
open Classical in
/-- **Transfer**: a window event that implies a sparse event has small limit probability. -/
lemma lim_le (hl : Long C a b) (h : IsLim a b μ) {R : ℕ} {E : Set (ℤ → ℕ)} (hE : Fin' R E)
    {S : ℕ → Prop} {δ : ℝ} (hS : ∀ M, (((range M).filter S).card : ℝ) ≤ δ * M)
    {K : ℕ} (hK : ∀ t, K ≤ t → view t ∈ E → S t) : μ.real E ≤ C * δ := by
  have h1 := h (BoundedContinuousFunction.indicator E hE.isClopen)
  have h2 : ∫ x, (BoundedContinuousFunction.indicator E hE.isClopen) x ∂μ = μ.real E := by
    have := integral_indicator_one (μ := μ) hE.isOpen.measurableSet
    simpa using this
  rw [h2] at h1
  have hb : Tendsto (fun k => (b k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl.tends
  have h3 : Tendsto (fun k => C * K / (b k : ℝ) + C * δ) atTop (𝓝 (0 + C * δ)) :=
    (hb.const_div_atTop _).add_const _
  rw [zero_add] at h3
  refine le_of_tendsto_of_tendsto h1 h3 ?_
  filter_upwards [hl.tends.eventually_ge_atTop 1] with k hk
  have hk' : (0 : ℝ) < b k := by exact_mod_cast hk
  have hd : 0 < (b k : ℝ) - a k := by
    have := hl.le k; by_contra hc
    have : C * ((b k : ℝ) - a k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl.pos.le (not_lt.1 hc)
    linarith
  have hsum : (∑ t ∈ Finset.Ico (a k) (b k),
      (BoundedContinuousFunction.indicator E hE.isClopen) (view t)) ≤ K + δ * b k := by
    have e : (∑ t ∈ Finset.Ico (a k) (b k),
        (BoundedContinuousFunction.indicator E hE.isClopen) (view t)) =
        (((Finset.Ico (a k) (b k)).filter fun t => view t ∈ E).card : ℝ) := by
      rw [card_filter]; push_cast
      exact sum_congr rfl fun t _ => by simp [Set.indicator_apply]
    rw [e]
    have : ((Finset.Ico (a k) (b k)).filter fun t => view t ∈ E) ⊆
        range K ∪ (range (b k)).filter S := by
      intro t ht
      simp only [mem_filter, mem_Ico, mem_union, mem_range] at ht ⊢
      by_cases g : t < K
      · exact Or.inl g
      · exact Or.inr ⟨ht.1.2, hK t (by omega) ht.2⟩
    have h4 := (card_le_card this).trans (card_union_le _ _)
    rw [card_range] at h4
    have h5 := hS (b k)
    have h6 : (((Finset.Ico (a k) (b k)).filter fun t => view t ∈ E).card : ℝ) ≤
        K + (((range (b k)).filter S).card : ℝ) := by exact_mod_cast h4
    linarith
  have hnn : 0 ≤ (K : ℝ) + δ * b k := le_trans (sum_nonneg fun t _ => by
    simp only [BoundedContinuousFunction.indicator_apply]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _) hsum
  calc _ ≤ (K + δ * b k) / ((b k : ℝ) - a k) := by gcongr
    _ ≤ (K + δ * b k) * (C / b k) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hnn
        rw [inv_eq_one_div, div_le_div_iff₀ hd hk']; linarith [hl.le k]
    _ = _ := by field_simp

/-- A window event that never happens far out has limit probability `0`. -/
lemma lim_null (hl : Long C a b) (h : IsLim a b μ) {R : ℕ} {E : Set (ℤ → ℕ)} (hE : Fin' R E)
    {K : ℕ} (hK : ∀ t, K ≤ t → view t ∉ E) : μ E = 0 := by
  have := lim_le hl h hE (S := fun _ => False) (δ := 0) (fun M => by simp) hK
  rw [mul_zero] at this
  exact (measureReal_eq_zero_iff).1 (le_antisymm this measureReal_nonneg)

lemma sh_view (t : ℕ) : sh (view t) = view (t + 1) := by
  funext z; simp only [sh, view]; congr 2; push_cast; ring

lemma sh_cont : Continuous sh := continuous_pi fun z => continuous_apply (z + 1)
lemma sh_meas : Measurable sh := sh_cont.measurable

/-- **Limit laws are shift-invariant.** -/
theorem lim_inv (hl : Long C a b) (h : IsLim a b μ) : MeasurePreserving sh μ μ := by
  refine ⟨sh_meas, ?_⟩
  have : IsProbabilityMeasure (μ.map sh) := (Measure.isProbabilityMeasure_map_iff sh_meas.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map sh_meas.aemeasurable f.continuous.aestronglyMeasurable]
  have h1 := h (f.compContinuous ⟨sh, sh_cont⟩)
  have h2 := h f
  refine tendsto_nhds_unique h1 ?_
  have h3 : Tendsto (fun k => (f (view (b k)) - f (view (a k))) / ((b k : ℝ) - a k)) atTop (𝓝 0) := by
    have hb : Tendsto (fun k => (b k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hl.tends
    have hd : Tendsto (fun k => (b k : ℝ) - a k) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) (hb.const_mul_atTop (inv_pos.2 hl.pos))
      rw [inv_mul_le_iff₀ hl.pos]; exact hl.le k
    refine squeeze_zero_norm' ?_ ((hd.const_div_atTop (2 * ‖f‖)))
    filter_upwards [hd.eventually_gt_atTop 0] with k hk
    rw [norm_div, Real.norm_of_nonneg hk.le]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    linarith [f.norm_coe_le_norm (view (b k)), f.norm_coe_le_norm (view (a k))]
  have := h2.add h3
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hl.tends.eventually_ge_atTop 1] with k hk
  have hab : a k ≤ b k := by
    have := hl.le k; have hk' : (1 : ℝ) ≤ b k := by exact_mod_cast hk
    by_contra hc
    have hc : (b k : ℝ) ≤ a k := by exact_mod_cast (not_le.1 hc).le
    have : C * ((b k : ℝ) - a k) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl.pos.le (by linarith)
    linarith
  rw [← add_div, ← Finset.sum_Ico_sub (fun t => f (view t)) hab, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  simp [sh_view]

/-! ### Words at both parities -/

/-- The word `w` stands at `z` in `x`. -/
def Occ (w : List ℕ) (x : ℤ → ℕ) (z : ℤ) : Prop := ∀ i (h : i < w.length), x (z + i) = w[i]

/-- `w` is a factor of `X`. -/
def Factor (w : List ℕ) : Prop := ∃ t, ∀ i (h : i < w.length), X (t + i) = w[i]

lemma Occ.fin (w : List ℕ) (z : ℤ) : Fin' (z.natAbs + w.length) {x | Occ w x z} :=
  fun x y h hx i hi => by rw [← h _ (by omega)]; exact hx i hi

/-- Almost every point has only factors of `X`. -/
theorem ae_factor (hl : Long C a b) (h : IsLim a b μ) :
    ∀ᵐ x ∂μ, ∀ w z, Occ w x z → Factor w := by
  rw [ae_all_iff]; intro w; rw [ae_all_iff]; intro z
  by_cases hw : Factor w
  · exact .of_forall fun _ _ => hw
  · have := lim_null hl h (Occ.fin w z) (K := z.natAbs) (fun t ht hx => hw ⟨(t + z).toNat, fun i hi => by
      rw [← hx i hi]; simp only [view]; congr 1; omega⟩)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with x hx hx'
    exact absurd hx' hx

lemma le_iter_one (n : ℕ) : n ≤ (P X)^[n + 2] 1 := by
  have := (tile_len n 0).1
  have h9 : n < 9 ^ n := Nat.lt_pow_self (by norm_num)
  simp only [zero_add] at this; omega

lemma geo_zero (c : ℝ) : Tendsto (fun J : ℕ => c * (1 / 8 : ℝ) ^ J) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num)
    (by norm_num)).const_mul c

lemma ae_occ (hl : Long C a b) (h : IsLim a b μ) {w : List ℕ} (hw : Factor w) {q : ℤ}
    (hq : q = 0 ∨ q = 1) : ∀ᵐ x ∂μ, ∃ z : ℤ, z % 2 = q ∧ Occ w x z := by
  obtain ⟨s, hs⟩ := hw
  set n := s + w.length + 2 with hn
  have hsn : s + w.length ≤ (P X)^[n] 1 := le_iter_one _
  set R : ℕ → ℕ := fun J => 225 * 9 ^ (n + (2 * 4 ^ (J + 1) + 1) - 2) + s with hR
  set E : ℕ → Set (ℤ → ℕ) := fun J =>
    {x | ∀ z : ℤ, z.natAbs ≤ R J → z % 2 = q → ¬ Occ w x z} with hE
  have hfin : ∀ J, Fin' (R J + w.length) (E J) := fun J x y hxy hx z hz hzq hy =>
    hx z hz hzq fun i hi => by rw [hxy _ (by omega)]; exact hy i hi
  have hbad : ∀ J, 2 * n + 10 ≤ J → ∀ t, 0 ≤ t → view t ∈ E J → Bad J n t := by
    intro J hJ t _ ht
    by_contra hb
    obtain ⟨i, h1, h2, h3⟩ := both (q := (q + t + s).toNat % 2)
      (by have := lt_four_pow J; omega) (by omega) hb (Nat.mod_lt _ (by norm_num))
    have m1 := mem_tile (n + (2 * 4 ^ (J + 1) + 1)) t
    have m2 := mem_tile (2 * 4 ^ (J + 1) + 1) i
    rw [h1] at m2
    have m3 := (P_iter_mono n).monotone m2.1
    have m4 := P_iter_mono n m2.2
    rw [← Function.iterate_add_apply, ] at m3 m4
    have m5 := (tile_len (n + (2 * 4 ^ (J + 1) + 1) - 2) (par^[n + (2 * 4 ^ (J + 1) + 1)] t)).2
    rw [show n + (2 * 4 ^ (J + 1) + 1) - 2 + 2 = n + (2 * 4 ^ (J + 1) + 1) by omega] at m5
    refine ht (((P X)^[n] i : ℤ) + s - t) (by simp only [hR]; omega) (by omega) fun k hk => ?_
    have h4 := h3.tile.2 (s + k) (by rw [P_iter_zero]; simp only [zero_add]; omega)
    rw [P_iter_zero, zero_add, hs k hk] at h4
    rw [h4]; simp only [view]; congr 1; omega
  have hnull : μ.real {x | ¬ ∃ z : ℤ, z % 2 = q ∧ Occ w x z} ≤ 0 := by
    refine ge_of_tendsto (geo_zero (C * (n + 1))) ?_
    filter_upwards [eventually_ge_atTop (2 * n + 10)] with J hJ
    refine (measureReal_mono (show {x | ¬ ∃ z : ℤ, z % 2 = q ∧ Occ w x z} ⊆ E J from
      fun x hx z _ hz hz' => hx ⟨z, hz, hz'⟩)).trans ?_
    have := lim_le hl h (hfin J) (S := Bad J n) (δ := (n + 1) * (1 / 8) ^ J)
      (fun M => by convert card_bad J n M) (hbad J hJ)
    linarith
  exact (measureReal_eq_zero_iff).1 (le_antisymm hnull measureReal_nonneg)

/-- Every factor of `X` stands in `x` at an even and at an odd place, and `x` has only factors
of `X`. -/
def Typ (x : ℤ → ℕ) : Prop :=
  (∀ w z, Occ w x z → Factor w) ∧
    ∀ w, Factor w → (∃ z : ℤ, z % 2 = 0 ∧ Occ w x z) ∧ ∃ z : ℤ, z % 2 = 1 ∧ Occ w x z

theorem ae_typ (hl : Long C a b) (h : IsLim a b μ) : ∀ᵐ x ∂μ, Typ x := by
  have h2 : ∀ᵐ x ∂μ, ∀ w, Factor w →
      (∃ z : ℤ, z % 2 = 0 ∧ Occ w x z) ∧ ∃ z : ℤ, z % 2 = 1 ∧ Occ w x z := by
    rw [ae_all_iff]; intro w
    by_cases hw : Factor w
    · filter_upwards [ae_occ hl h hw (.inl rfl), ae_occ hl h hw (.inr rfl)] with x h1 h2 _
      exact ⟨h1, h2⟩
    · exact .of_forall fun _ h => absurd h hw
  filter_upwards [ae_factor hl h, h2] with x h1 h2 using ⟨h1, h2⟩

/-! ### The lock -/

open Classical in
/-- `D J` at some site with the property `p`. -/
noncomputable def pick (J : ℕ) (p : ℕ → Prop) : ℕ := if h : ∃ t, p t then D J h.choose else 0

/-- `D J`, read off a two-sided sequence. -/
noncomputable def g (J : ℕ) (x : ℤ → ℕ) : ℕ :=
  pick J fun t => rD J ≤ t ∧ ∀ z : ℤ, z.natAbs ≤ rD J → view t z = x z

lemma g_view {J t : ℕ} (ht : rD J ≤ t) : g J (view t) = D J t := by
  have h : ∃ t', rD J ≤ t' ∧ ∀ z : ℤ, z.natAbs ≤ rD J → view t' z = view t z := ⟨t, ht, fun _ _ => rfl⟩
  unfold g pick; rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  generalize h.choose = c at h1 h2 ⊢
  refine D_local ⟨h1, ht, fun u hu => ?_⟩
  have := h2 ((u : ℤ) - rD J) (by omega)
  simp only [view] at this
  convert this using 2 <;> omega

lemma g_congr {J : ℕ} {x y : ℤ → ℕ} (h : ∀ z : ℤ, z.natAbs ≤ rD J → x z = y z) : g J x = g J y := by
  have : (fun t => rD J ≤ t ∧ ∀ z : ℤ, z.natAbs ≤ rD J → view t z = x z) =
      fun t => rD J ≤ t ∧ ∀ z : ℤ, z.natAbs ≤ rD J → view t z = y z := by
    funext t; refine propext (and_congr_right fun _ => forall₂_congr fun z hz => by rw [h z hz])
  unfold g; rw [this]

lemma g_meas (J : ℕ) (c : ℕ) : MeasurableSet {x | g J x = c} :=
  (Fin'.isOpen (R := rD J) (E := {x | g J x = c})
    fun _ _ h hx => (g_congr h).symm.trans hx).measurableSet

open Classical in
/-- The lock: the eventual value of `g J`, as a sign. -/
noncomputable def lock (x : ℤ → ℕ) : ℝ := if ∀ᶠ J in atTop, g J x = 0 then 1 else -1

lemma lock_meas : Measurable lock := by
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x | ∀ᶠ J in atTop, g J x = 0} = ⋃ N, ⋂ J, ⋂ _ : N ≤ J, {x | g J x = 0} := by
    ext x; simp [eventually_atTop]
  rw [this]
  exact .iUnion fun N => .iInter fun J => .iInter fun _ => g_meas J 0

lemma lock_val (x : ℤ → ℕ) : lock x = 1 ∨ lock x = -1 := by unfold lock; split_ifs <;> simp

lemma Bad.mono {J J' n t : ℕ} (h : Bad J' n t) (hJ : J ≤ J') : Bad J n t := by
  obtain ⟨j, hj, h⟩ := h; exact ⟨j, by omega, h⟩

lemma g_lt (J : ℕ) (x : ℤ → ℕ) : g J x < 2 := by
  unfold g pick; split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

lemma summable_bad {E : ℕ → Set (ℤ → ℕ)} {c : ℝ} (h : ∀ J, μ.real (E J) ≤ c * (1 / 8) ^ J) :
    ∀ᵐ x ∂μ, ∀ᶠ J in atTop, x ∉ E J := by
  refine ae_eventually_notMem ?_
  have hs : Summable fun J => μ.real (E J) := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) h
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c)
  have := hs.tsum_ofReal_ne_top
  simpa [Measure.real, ENNReal.ofReal_toReal, measure_ne_top] using this

open Classical in
/-- **Every limit law has a measurable parity lock.** -/
theorem ae_lock (hl : Long C a b) (h : IsLim a b μ) : ∀ᵐ x ∂μ, lock (sh x) = - lock x := by
  have h1 : ∀ᵐ x ∂μ, ∀ᶠ J in atTop, x ∉ {x | g J x ≠ g (J + 1) x} := by
    refine summable_bad (c := C * 2) fun J => ?_
    have := lim_le hl h (E := {x | g J x ≠ g (J + 1) x}) (R := max (rD J) (rD (J + 1)))
      (fun x y hxy hx => by
        have a := g_congr (J := J) fun z hz => hxy z (hz.trans (le_max_left _ _))
        have b := g_congr (J := J + 1) fun z hz => hxy z (hz.trans (le_max_right _ _))
        rw [Set.mem_ofPred_eq] at hx ⊢; rwa [← a, ← b])
      (S := Bad J 1) (δ := (1 + 1) * (1 / 8) ^ J) (fun M => by have := card_bad J 1 M; push_cast at this; convert this)
      (K := max (rD J) (rD (J + 1))) (fun t ht hx => by
        by_contra hb
        refine hx ?_
        rw [g_view (by omega), g_view (by omega), D_good le_rfl hb,
          D_good le_rfl fun hb' => hb (hb'.mono (by omega))])
    linarith
  have h2 : ∀ᵐ x ∂μ, ∀ᶠ J in atTop, x ∉ {x | g J x + g J (sh x) ≠ 1} := by
    refine summable_bad (c := C * 6) fun J => ?_
    have := lim_le hl h (E := {x | g J x + g J (sh x) ≠ 1}) (R := rD J + 1)
      (fun x y hxy hx => by
        have a := g_congr (J := J) fun z hz => hxy z (by omega)
        have b := g_congr (J := J) (x := sh x) (y := sh y) fun z hz => hxy (z + 1) (by omega)
        rw [Set.mem_ofPred_eq] at hx ⊢; rwa [← a, ← b])
      (S := fun t => 1 ≤ t ∧ (Bad J 1 t ∨ Bad J 1 (t + 1))) (δ := 6 * (1 / 8) ^ J) (fun M => by
        have c0 : (((range M).filter (Bad J 1)).card : ℝ) ≤ ((1 : ℕ) + 1) * (1 / 8) ^ J * M := by
          convert card_bad J 1 M
        have c1 : (((range (M + 1)).filter (Bad J 1)).card : ℝ) ≤
            ((1 : ℕ) + 1) * (1 / 8) ^ J * (M + 1 : ℕ) := by convert card_bad J 1 (M + 1)
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · simp
        have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
        have hsub : ((range M).filter fun t => 1 ≤ t ∧ (Bad J 1 t ∨ Bad J 1 (t + 1))).card ≤
            ((range M).filter (Bad J 1)).card + ((range (M + 1)).filter (Bad J 1)).card := by
          have e : ((range M).filter fun t => Bad J 1 (t + 1)).card ≤
              ((range (M + 1)).filter (Bad J 1)).card :=
            card_le_card_of_injOn (· + 1) (fun t ht => by
              simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ht ⊢; exact ⟨by omega, ht.2⟩)
              (fun _ _ _ _ h => by simpa using h)
          refine (card_le_card (t := (range M).filter (Bad J 1) ∪
            (range M).filter fun t => Bad J 1 (t + 1)) fun t ht => ?_).trans
            ((card_union_le _ _).trans (by omega))
          simp only [mem_filter, mem_union] at ht ⊢; tauto
        have hsub' : (((range M).filter fun t => 1 ≤ t ∧ (Bad J 1 t ∨ Bad J 1 (t + 1))).card : ℝ) ≤
            (((range M).filter (Bad J 1)).card : ℝ) + ((range (M + 1)).filter (Bad J 1)).card := by
          exact_mod_cast hsub
        push_cast at c0 c1
        have : (0 : ℝ) < (1 / 8) ^ J := by positivity
        have h7 : (1 / 8 : ℝ) ^ J * 1 ≤ (1 / 8) ^ J * M := by gcongr
        have h8 := hsub'.trans (add_le_add c0 c1)
        generalize (1 / 8 : ℝ) ^ J = e at *
        convert h8.trans (show _ ≤ 6 * e * M by nlinarith))
      (K := rD J + 1) (fun t ht hx => by
        refine ⟨by omega, ?_⟩
        by_contra hb
        push Not at hb
        refine hx ?_
        rw [sh_view, g_view (by omega), g_view (by omega), D_good le_rfl hb.1, D_good le_rfl hb.2]
        omega)
    linarith
  filter_upwards [h1, h2] with x h1 h2
  obtain ⟨J1, h1⟩ := eventually_atTop.1 h1
  obtain ⟨J2, h2⟩ := eventually_atTop.1 h2
  set N := max J1 J2 with hN
  have hc : ∀ J ≥ N, g J x = g N x := by
    intro J hJ; induction J, hJ using Nat.le_induction with
    | base => rfl
    | succ J hJ ih =>
      have := h1 J (by omega)
      rw [← not_not.1 this, ih]
  have hs : ∀ J ≥ N, g J x + g J (sh x) = 1 := fun J hJ => by
    exact not_not.1 (h2 J (by omega))
  have key : ∀ y c, (∀ J ≥ N, g J y = c) → lock y = if c = 0 then 1 else -1 := by
    intro y c hy
    unfold lock
    congr 1
    refine propext ⟨fun h => ?_, fun h => eventually_atTop.2 ⟨N, fun J hJ => by rw [hy J hJ, h]⟩⟩
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    rw [← hy (max M N) (by omega)]; exact hM _ (by omega)
  have hx2 := g_lt N x
  have hsN := hs N le_rfl
  rw [key x (g N x) hc, key (sh x) (1 - g N x) (fun J hJ => by have := hs J hJ; rw [hc J hJ] at this; omega)]
  rcases (show g N x = 0 ∨ g N x = 1 by omega) with e | e <;> simp [e]

end lim

/-! ### No continuous lock -/

/-- The law `ν` has a parity lock that is continuous on its support. -/
def ContLock (ν : Measure (ℤ → ℕ)) : Prop :=
  ∃ f : (ℤ → ℕ) → ℝ, ContinuousOn f ν.support ∧ (∀ᵐ x ∂ν, f x = 1 ∨ f x = -1) ∧
    ∀ᵐ x ∂ν, f (sh x) = - f x

/-- Translation by `z`. -/
def tr (z : ℤ) (x : ℤ → ℕ) : ℤ → ℕ := fun u => x (u + z)

lemma tr_meas (z : ℤ) : Measurable (tr z) :=
  (continuous_pi fun u => continuous_apply (u + z) : Continuous (tr z)).measurable

lemma tr_mp {ν : Measure (ℤ → ℕ)} (h : MeasurePreserving sh ν ν) (z : ℤ) :
    MeasurePreserving (tr z) ν ν := by
  have h1 : MeasurePreserving (tr (-1)) ν ν := by
    refine ⟨tr_meas _, ?_⟩
    conv_lhs => rw [← h.map_eq]
    rw [Measure.map_map (tr_meas _) sh_meas]
    have : tr (-1) ∘ sh = id := by funext x u; simp [tr, sh]
    rw [this, Measure.map_id]
  induction z using Int.induction_on with
  | zero => convert MeasurePreserving.id ν using 1; funext x u; simp [tr]
  | succ k ih => convert h.comp ih using 1; funext x u; simp only [tr, sh, Function.comp]; congr 1; ring
  | pred k ih => convert h1.comp ih using 1; funext x u; simp only [tr, Function.comp]; congr 1; ring

/-- **No continuous lock** for an invariant law whose typical points are `Typ`. -/
theorem no_cont {ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure ν] (hν : MeasurePreserving sh ν ν)
    (ht : ∀ᵐ x ∂ν, Typ x) : ¬ ContLock ν := by
  rintro ⟨f, hc, hv, hs⟩
  have hall : ∀ᵐ x ∂ν, Typ x ∧ ∀ z : ℤ, tr z x ∈ ν.support ∧ (f (tr z x) = 1 ∨ f (tr z x) = -1) ∧
      f (sh (tr z x)) = - f (tr z x) := by
    refine ht.and (ae_all_iff.2 fun z => ?_)
    exact (tr_mp hν z).quasiMeasurePreserving.ae ((show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).and (hv.and hs))
  obtain ⟨x, hx, hz⟩ := hall.exists
  -- the sign alternates along the orbit
  have alt : ∀ z : ℤ, f (tr z x) = if z % 2 = 0 then f (tr 0 x) else - f (tr 0 x) := by
    have step : ∀ z, f (tr (z + 1) x) = - f (tr z x) := fun z => by
      rw [← (hz z).2.2]; congr 1; funext u; simp only [tr, sh]; congr 1; ring
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih => rw [step, ih]; split_ifs <;> first | omega | simp
    | pred k ih =>
      have := step (-k - 1)
      rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at this
      rw [← neg_eq_iff_eq_neg.2 this]; split_ifs <;> first | omega | simp
  -- a window on which `f` is nearly constant
  have h0 := (hc (tr 0 x) (hz 0).1)
  have h1 := h0 (Metric.ball_mem_nhds _ one_pos)
  rw [Filter.mem_map, mem_nhdsWithin] at h1
  obtain ⟨O, hO, hxO, hOs⟩ := h1
  obtain ⟨I, u, hu, hIO⟩ := isOpen_pi_iff.1 hO _ hxO
  set R := I.sup Int.natAbs with hR
  set w : List ℕ := List.ofFn fun i : Fin (2 * R + 1) => x (-(R : ℤ) + i) with hw
  have hocc : Occ w x (-(R : ℤ)) := fun i hi => by simp only [hw, List.getElem_ofFn]
  obtain ⟨⟨z0, e0, o0⟩, z1, e1, o1⟩ := hx.2 w (hx.1 w _ hocc)
  have close : ∀ z, Occ w x z → f (tr (z + R) x) = f (tr 0 x) := by
    intro z ho
    have : tr (z + R) x ∈ O := hIO fun v hv => by
      have hv' : v.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hv
      have := ho (v + R).toNat (by simp [hw]; omega)
      simp only [hw, List.getElem_ofFn] at this
      have e : tr (z + R) x v = tr 0 x v := by
        simp only [tr]
        convert this using 2 <;> omega
      rw [e]; exact (hu v hv).2
    have h2 : f (tr (z + R) x) ∈ Metric.ball (f (tr 0 x)) 1 := hOs ⟨this, (hz _).1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
    rcases (hz (z + R)).2.1 with a | a <;> rcases (hz 0).2.1 with b | b <;> rw [a, b] at h2 ⊢ <;>
      norm_num at h2
  have c0 := close z0 o0
  have c1 := close z1 o1
  rw [alt] at c0 c1
  have hne : f (tr 0 x) ≠ 0 := by rcases (hz 0).2.1 with b | b <;> rw [b] <;> norm_num
  have hne' : - f (tr 0 x) ≠ f (tr 0 x) := fun h => hne (by linarith)
  split_ifs at c0 c1
  all_goals first | omega | exact hne' c0 | exact hne' c1

/-- **Both values on every cylinder** (v1.1 of the note). For an invariant law whose typical
points are `Typ`, a parity lock takes each of the values `1` and `-1` with positive probability on
every cylinder `{x | Occ w x 0}` of positive measure. So no version of it is continuous at any point
of the support. -/
theorem both_values {ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving sh ν ν) (ht : ∀ᵐ x ∂ν, Typ x) {f : (ℤ → ℕ) → ℝ}
    (hv : ∀ᵐ x ∂ν, f x = 1 ∨ f x = -1) (hs : ∀ᵐ x ∂ν, f (sh x) = - f x) {w : List ℕ}
    (hw : 0 < ν {x | Occ w x 0}) {c : ℝ} (hc : c = 1 ∨ c = -1) :
    0 < ν ({x | Occ w x 0} ∩ {x | f x = c}) := by
  obtain ⟨y, hy, hy'⟩ : ∃ y, Occ w y 0 ∧ Typ y := by
    by_contra hcon
    push Not at hcon
    exact hw.ne' (measure_mono_null (fun x hx => hcon x hx) ht)
  have hF : Factor w := hy'.1 w 0 hy
  rw [pos_iff_ne_zero]
  intro h0
  have hN : ∀ᵐ x ∂ν, ¬ (Occ w x 0 ∧ f x = c) := by
    rw [ae_iff]; simp only [not_not]; exact h0
  have hall : ∀ᵐ x ∂ν, Typ x ∧ ∀ z : ℤ, (f (tr z x) = 1 ∨ f (tr z x) = -1) ∧
      f (sh (tr z x)) = - f (tr z x) ∧ ¬ (Occ w (tr z x) 0 ∧ f (tr z x) = c) := by
    refine ht.and (ae_all_iff.2 fun z => ?_)
    exact (tr_mp hν z).quasiMeasurePreserving.ae (hv.and (hs.and hN))
  obtain ⟨x, hx, hz⟩ := hall.exists
  have step : ∀ z, f (tr (z + 1) x) = - f (tr z x) := fun z => by
    rw [← (hz z).2.1]; congr 1; funext u; simp only [tr, sh]; congr 1; ring
  have alt : ∀ z : ℤ, f (tr z x) = if z % 2 = 0 then f (tr 0 x) else - f (tr 0 x) := by
    intro z
    induction z using Int.induction_on with
    | zero => simp
    | succ k ih => rw [step, ih]; split_ifs <;> first | omega | simp
    | pred k ih =>
      have := step (-k - 1)
      rw [show -(k : ℤ) - 1 + 1 = -k by ring, ih] at this
      rw [← neg_eq_iff_eq_neg.2 this]; split_ifs <;> first | omega | simp
  have occ_tr : ∀ z, Occ w x z → Occ w (tr z x) 0 := fun z ho i hi => by
    simp only [tr, zero_add]; rw [← ho i hi]; congr 1; ring
  obtain ⟨⟨z0, e0, o0⟩, z1, e1, o1⟩ := hx.2 w hF
  have n0 := (hz z0).2.2
  have n1 := (hz z1).2.2
  rw [alt, if_pos e0] at n0
  rw [alt, if_neg (by omega)] at n1
  rcases (hz 0).1 with a | a <;> rcases hc with rfl | rfl <;> rw [a] at n0 n1
  · exact n0 ⟨occ_tr _ o0, rfl⟩
  · exact n1 ⟨occ_tr _ o1, by norm_num⟩
  · exact n1 ⟨occ_tr _ o1, by norm_num⟩
  · exact n0 ⟨occ_tr _ o0, rfl⟩

/-! ### Prefix limits and row limits -/

/-- A weak limit of the laws of the prefixes `[0, M k)`. -/
def PrefixLimit (μ : Measure (ℤ → ℕ)) : Prop :=
  ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧ IsLim (fun _ => 0) M μ

/-- A weak limit of the laws of the rows `[u j, u (j+1))`, `u j = P^j 2`. -/
def RowLimit (μ : Measure (ℤ → ℕ)) : Prop :=
  ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
    IsLim (fun k => (P X)^[j k] 2) (fun k => (P X)^[j k + 1] 2) μ

lemma five_le_P (i : ℕ) : 5 * i ≤ P X i := by
  induction i with
  | zero => simp
  | succ i ih => rw [P_succ]; have := X_le i; omega

lemma five_iter (j : ℕ) : j ≤ (P X)^[j] 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']; have := five_le_P ((P X)^[j] 2)
    have : 0 < (P X)^[j] 2 := by
      have := P_iter_mono j (show 0 < 2 by norm_num); omega
    omega

theorem PrefixLimit.long {μ : Measure (ℤ → ℕ)} (h : PrefixLimit μ) :
    ∃ C a b, Long C a b ∧ IsLim a b μ := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨1, _, _, ⟨one_pos, fun k => by simp, hM⟩, h⟩

theorem RowLimit.long {μ : Measure (ℤ → ℕ)} (h : RowLimit μ) :
    ∃ C a b, Long C a b ∧ IsLim a b μ := by
  obtain ⟨j, hj, h⟩ := h
  refine ⟨2, _, _, ⟨two_pos, fun k => ?_, ?_⟩, h⟩
  · have := five_le_P ((P X)^[j k] 2)
    rw [← Function.iterate_succ_apply' (P X)] at this
    have : (5 : ℝ) * ((P X)^[j k] 2 : ℕ) ≤ ((P X)^[j k + 1] 2 : ℕ) := by exact_mod_cast this
    have : (0 : ℝ) ≤ ((P X)^[j k] 2 : ℕ) := Nat.cast_nonneg _
    linarith
  · exact tendsto_atTop_mono (fun k => (Nat.le_succ _).trans (five_iter (j k + 1))) hj

/-- **Theorem D, the limit laws.** Every prefix limit and every row limit is shift-invariant and has
a measurable parity lock. In every decomposition into ergodic laws, almost every component `ν` has
the property that `ν`-almost every point contains every word of positive `ν`-probability at an even
and at an odd place; so neither `μ` nor almost any component has a lock that is continuous on its
support. -/
theorem limits {μ : Measure (ℤ → ℕ)} [IsProbabilityMeasure μ] (h : PrefixLimit μ ∨ RowLimit μ) :
    MeasurePreserving sh μ μ ∧
    (∃ f : (ℤ → ℕ) → ℝ, Measurable f ∧ (∀ x, f x = 1 ∨ f x = -1) ∧ ∀ᵐ x ∂μ, f (sh x) = - f x) ∧
    ¬ ContLock μ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
      (κ : ProbabilityTheory.Kernel Ω (ℤ → ℕ)) [ProbabilityTheory.IsMarkovKernel κ],
      μ = π.bind κ → (∀ᵐ ω ∂π, Ergodic sh (κ ω)) →
      ∀ᵐ ω ∂π, (∀ w, 0 < κ ω {x | Occ w x 0} → ∀ᵐ x ∂κ ω,
        (∃ z : ℤ, z % 2 = 0 ∧ Occ w x z) ∧ ∃ z : ℤ, z % 2 = 1 ∧ Occ w x z) ∧ ¬ ContLock (κ ω) := by
  obtain ⟨C, a, b, hl, hμ⟩ := h.elim (·.long) (·.long)
  have hT := ae_typ hl hμ
  refine ⟨lim_inv hl hμ, ⟨lock, lock_meas, lock_val, ae_lock hl hμ⟩, no_cont (lim_inv hl hμ) hT, ?_⟩
  intro Ω _ π _ κ _ hd he
  rw [hd] at hT
  filter_upwards [he, Measure.ae_ae_of_ae_comp hT] with ω h1 h2
  refine ⟨fun w hw => ?_, no_cont h1.toMeasurePreserving h2⟩
  obtain ⟨x, hx, hx'⟩ : ∃ x, Occ w x 0 ∧ Typ x := by
    by_contra hc
    push Not at hc
    refine hw.ne' (measure_mono_null (fun x hx => ?_) h2)
    exact hc x hx
  filter_upwards [h2] with y hy using hy.2 w (hx'.1 w 0 hx)

/-- **Theorem D, the sentence added in v1.1.** For every prefix or row limit `μ`, and for almost
every ergodic component, any parity lock takes both values with positive probability on every
cylinder of positive measure; so no version of it is continuous at any point of the support. -/
theorem limits_both {μ : Measure (ℤ → ℕ)} [IsProbabilityMeasure μ] (h : PrefixLimit μ ∨ RowLimit μ) :
    (∀ (f : (ℤ → ℕ) → ℝ), (∀ᵐ x ∂μ, f x = 1 ∨ f x = -1) → (∀ᵐ x ∂μ, f (sh x) = - f x) →
      ∀ w c, 0 < μ {x | Occ w x 0} → (c = 1 ∨ c = -1) →
        0 < μ ({x | Occ w x 0} ∩ {x | f x = c})) ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
      (κ : ProbabilityTheory.Kernel Ω (ℤ → ℕ)) [ProbabilityTheory.IsMarkovKernel κ],
      μ = π.bind κ → (∀ᵐ ω ∂π, Ergodic sh (κ ω)) →
      ∀ᵐ ω ∂π, ∀ (f : (ℤ → ℕ) → ℝ), (∀ᵐ x ∂κ ω, f x = 1 ∨ f x = -1) →
        (∀ᵐ x ∂κ ω, f (sh x) = - f x) → ∀ w c, 0 < κ ω {x | Occ w x 0} → (c = 1 ∨ c = -1) →
          0 < κ ω ({x | Occ w x 0} ∩ {x | f x = c}) := by
  obtain ⟨C, a, b, hl, hμ⟩ := h.elim (·.long) (·.long)
  have hT := ae_typ hl hμ
  refine ⟨fun f hv hs w c hw hc => both_values (lim_inv hl hμ) hT hv hs hw hc, ?_⟩
  intro Ω _ π _ κ _ hd he
  rw [hd] at hT
  filter_upwards [he, Measure.ae_ae_of_ae_comp hT] with ω h1 h2
  exact fun f hv hs w c hw hc => both_values h1.toMeasurePreserving h2 hv hs hw hc

end CT
end Kol
