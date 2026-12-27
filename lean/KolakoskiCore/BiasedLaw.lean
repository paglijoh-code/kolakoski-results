/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.BiasedTypes
import KolakoskiCore.LiftZ
import Foundations.Dynamics.Ergodic.CesaroLimit

/-!
# Biased fixed laws: Theorem 1

* `exists_fixed_law`: **Theorem 1(a)**, first part. (R) and (S) at `b > 1` give a shift-invariant
  probability on the smooth hull which is its own normalised run-start derivative, of mean `b`.
* `dh_le`: the bound (1), `d_h(μ;b) ≤ D_k + 2^{k+1}/h`.
* `exists_regular_fixed_law`: **Theorem 1(a)**, second part. With (V) the law is regular.
* `theorem1`: the criterion, with the imported Proposition 4.1 as a hypothesis.

The limit is taken along Cesàro averages of the measures carried by the `n`-tiles
(`MeasureTheory.exists_cesaro_limit`), in place of the note's monotone limit on cylinders.
-/

namespace Kol
namespace BFL

open List Filter Topology Kol.Pack TT MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### Two-sided smooth sequences carrying the tiles -/

/-- A two-sided smooth sequence that carries the `n`-tile of `t` at `0`. -/
noncomputable def pad : ℕ → (t : IT) → {x : ℤ → Bool // x ∈ Xs}
  | 0, t => ⟨(LZ.exists_smooth_letter t.1).choose, (LZ.exists_smooth_letter t.1).choose_spec.1⟩
  | n + 1, t => ⟨(LZ.exists_smooth_lift (t.2 n) (pad n t).2).choose,
      (LZ.exists_smooth_lift (t.2 n) (pad n t).2).choose_spec.1⟩

lemma pad_zero (t : IT) : (pad 0 t).1 0 = t.1 := (LZ.exists_smooth_letter t.1).choose_spec.2

lemma pad_succ (n : ℕ) (t : IT) : IsRS (pad (n + 1) t).1 0 ∧ (pad (n + 1) t).1 0 = t.2 n ∧
    Dz (pad (n + 1) t).1 = (pad n t).1 :=
  (LZ.exists_smooth_lift (t.2 n) (pad n t).2).choose_spec.2

lemma wd_pad : ∀ (n : ℕ) (t : IT), wd (pad n t).1 0 (L n t) = word n t
  | 0, t => by rw [L_zero, wd_one, pad_zero, word_zero]
  | n + 1, t => by
    obtain ⟨h0, h1, h2⟩ := pad_succ n t
    have h := wd_rs (noTri_of_mem_Xs (pad (n + 1) t).2) h0 (L n t)
    rw [h1, h2, wd_pad n t, ← word_succ_last] at h
    have hl := congrArg List.length h
    rw [length_wd] at hl
    rw [← h, L, ← hl]

lemma rs_pad (n : ℕ) (t : IT) : rs (pad (n + 1) t).1 (L n t) = L (n + 1) t := by
  obtain ⟨h0, h1, h2⟩ := pad_succ n t
  have hN := noTri_of_mem_Xs (pad (n + 1) t).2
  have h := wd_rs hN h0 (L n t)
  rw [h1, h2, wd_pad n t, ← word_succ_last] at h
  have hl := congrArg List.length h
  rw [length_wd] at hl
  have := rs_nonneg hN h0 (L n t)
  have e : L (n + 1) t = (word (n + 1) t).length := rfl
  rw [e, ← hl]; omega

/-! ### The measures on the tiles -/

/-- The sum of `f` over the positions of the `n`-tile. -/
noncomputable def Ph (n : ℕ) (f : (ℤ → Bool) → ℝ≥0∞) (t : IT) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (L n t), f (zsh i (pad n t).1)

open Classical in
/-- Counting over run starts of the `(n+1)`-tile is counting over the `n`-tile. -/
lemma Ph_succ (n : ℕ) (f : (ℤ → Bool) → ℝ≥0∞) (t : IT) :
    Ph (n + 1) (fun x => if x ∈ Bs then f (Dz x) else 0) t = Ph n f t := by
  obtain ⟨h0, -, h2⟩ := pad_succ n t
  have hN := noTri_of_mem_Xs (pad (n + 1) t).2
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range (rs (pad (n + 1) t).1 N).toNat,
      (if zsh i (pad (n + 1) t).1 ∈ Bs then f (Dz (zsh i (pad (n + 1) t).1)) else 0) =
      ∑ i ∈ Finset.range N, f (zsh i (pad n t).1) := by
    generalize (pad (n + 1) t).1 = x at *
    rw [← h2]
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := rs_nonneg hN h0 N
      have hc : (((rs x N).toNat : ℕ) : ℤ) = rs x N := by omega
      have e : (rs x ((N + 1 : ℕ) : ℤ)).toNat = (rs x N).toNat + val (Dz x N) := by
        rw [show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by push_cast; ring, rs_succ_eq hN h0]; omega
      have h1 : zsh (rs x N) x ∈ Bs := by
        rw [mem_Bs_iff, isRS_zsh, zero_add]; exact isRS_rs hN h0 _
      rw [e, Finset.sum_range_succ, ← ih]
      cases hD : Dz x N
      · rw [val_false, Finset.sum_range_succ, hc, ite_eq_left h1, Dz_shift hN h0]
      · have h3 : zsh (rs x N + 1) x ∉ Bs := by
          rw [mem_Bs_iff, isRS_zsh, IsRS, not_not]
          simp only [Dz, decide_eq_true_eq] at hD
          rw [show 0 + (rs x N + 1) - 1 = rs x N by ring, zero_add]; exact hD
        rw [val_true, show (rs x N).toNat + 2 = (rs x N).toNat + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ]
        push_cast
        rw [hc, ite_eq_left h1, ite_eq_right h3, Dz_shift hN h0, add_zero]
  rw [Ph, Ph, ← key, rs_pad]; rfl

variable {e : IT} {z : ℝ≥0∞}

/-- The measure carried by the `n`-tiles with weights `q`. -/
noncomputable def nu (e : IT) (z : ℝ≥0∞) (n : ℕ) : Measure (ℤ → Bool) :=
  Measure.sum fun t : IT => (z ^ n * qrow e z t) •
    ∑ i ∈ Finset.range (L n t), Measure.dirac (zsh i (pad n t).1)

lemma lintegral_nu (n : ℕ) (f : (ℤ → Bool) → ℝ≥0∞) :
    ∫⁻ x, f x ∂nu e z n = z ^ n * ((SS e z)⁻¹ * lam e z (Ph n f)) := by
  rw [nu, lintegral_sum_measure, ← tsum_qrow, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, mul_assoc]
  simp only [lintegral_dirac, Ph]

lemma SS_ne_zero : SS e z ≠ 0 := (zero_lt_one.trans_le one_le_SS).ne'

lemma nu_const (hR : CondR e z) (hS : CondS e z) (n : ℕ) :
    z ^ n * ((SS e z)⁻¹ * lam e z fun t => (L n t : ℝ≥0∞)) = 1 := by
  rw [mul_left_comm, lam_L hR, ENNReal.inv_mul_cancel SS_ne_zero hS]

lemma nu_prob (hR : CondR e z) (hS : CondS e z) (n : ℕ) : IsProbabilityMeasure (nu e z n) :=
  ⟨by
    have h := lintegral_nu (e := e) (z := z) n fun _ => 1
    rw [lintegral_one] at h
    have h1 : Ph n (fun _ => 1) = fun t => (L n t : ℝ≥0∞) := by funext t; simp [Ph]
    rw [h, h1, nu_const hR hS n]⟩

/-- Comparison of integrals from a comparison on every tile. -/
lemma lintegral_nu_le (hS : CondS e z) (n : ℕ) {f g : (ℤ → Bool) → ℝ≥0∞} {C : ℝ≥0∞}
    (h : ∀ t, Ph n f t ≤ Ph n g t + C) :
    ∫⁻ x, f x ∂nu e z n ≤ ∫⁻ x, g x ∂nu e z n + C * z ^ n := by
  have h1 : lam e z (Ph n f) ≤ lam e z (Ph n g) + C * SS e z := by
    rw [← lam_one, ← lam_mul, ← lam_add]
    exact lam_mono fun t => by rw [mul_one]; exact h t
  rw [lintegral_nu, lintegral_nu]
  calc z ^ n * ((SS e z)⁻¹ * lam e z (Ph n f))
      ≤ z ^ n * ((SS e z)⁻¹ * (lam e z (Ph n g) + C * SS e z)) := by gcongr
    _ = z ^ n * ((SS e z)⁻¹ * lam e z (Ph n g)) + z ^ n * C * ((SS e z)⁻¹ * SS e z) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel SS_ne_zero hS, mul_one, mul_comm C]

/-! ### Invariance, the derivative, smoothness -/

lemma le_nndist (f : (ℤ → Bool) →ᵇ ℝ≥0) (x : ℤ → Bool) : (f x : ℝ≥0∞) ≤ nndist f 0 :=
  ENNReal.coe_le_coe.mpr
    (by simpa using BoundedContinuousFunction.nndist_coe_le_nndist (f := f) (g := 0) x)

lemma tsum_err {C : ℝ≥0∞} (hC : C ≠ ∞) (hz1 : z < 1) : ∑' n, C * z ^ n ≠ ∞ := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hz1).ne')

lemma Ph_shift (n : ℕ) (f : (ℤ → Bool) → ℝ≥0∞) (t : IT) :
    Ph n (fun x => f (zsh 1 x)) t + f (pad n t).1 =
      Ph n f t + f (zsh (L n t) (pad n t).1) := by
  have h : ∀ i : ℕ, zsh 1 (zsh i (pad n t).1) = zsh ((i + 1 : ℕ) : ℤ) (pad n t).1 := fun i => by
    rw [zsh_zsh]; congr 1; push_cast; ring
  simp only [Ph, h]
  rw [← Finset.sum_range_succ (fun i : ℕ => f (zsh i (pad n t).1)), Finset.sum_range_succ']
  simp

variable {μ : Measure (ℤ → Bool)}

/-- Bundle the shift. -/
noncomputable def shB (f : (ℤ → Bool) →ᵇ ℝ≥0) : (ℤ → Bool) →ᵇ ℝ≥0 :=
  f.compContinuous ⟨zsh 1, OM.continuous_zsh 1⟩

lemma limit_inv [IsProbabilityMeasure μ] (hS : CondS e z) (hz1 : z < 1)
    (hμ : IsCesaroLimit (nu e z) μ) : MeasurePreserving (zsh 1) μ μ := by
  refine ⟨measurable_zsh 1, ?_⟩
  have : IsFiniteMeasure (μ.map (zsh 1)) := inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  rw [lintegral_map (by fun_prop) (measurable_zsh 1)]
  have hC : (nndist f 0 : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  refine le_antisymm ?_ ?_
  · refine hμ.of_le (f := shB f) (g := f) (tsum_err hC hz1) fun n => lintegral_nu_le hS n fun t => ?_
    refine le_trans le_self_add ((Ph_shift n (fun x => (f x : ℝ≥0∞)) t).le.trans ?_)
    gcongr; exact ENNReal.coe_le_coe.mp (le_nndist f _)
  · refine hμ.of_le (f := f) (g := shB f) (tsum_err hC hz1) fun n => lintegral_nu_le hS n fun t => ?_
    refine le_trans le_self_add ((Ph_shift n (fun x => (f x : ℝ≥0∞)) t).ge.trans ?_)
    gcongr
    · exact le_rfl
    · exact ENNReal.coe_le_coe.mp (le_nndist f _)

open Classical in
/-- `1_B · (f ∘ Dz)` as a bounded continuous function. -/
noncomputable def dzB (f : (ℤ → Bool) →ᵇ ℝ≥0) : (ℤ → Bool) →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => if x ∈ Bs then f (Dz x) else 0,
      continuous_if (fun a ha => by
        change a ∈ frontier Bs at ha
        rw [OM.isClopen_Bs.frontier_eq] at ha; exact ha.elim)
        (f.continuous.comp OM.continuous_Dz).continuousOn continuousOn_const⟩

open Classical in
lemma limit_deriv [IsProbabilityMeasure μ] (hR : CondR e z) (hS : CondS e z) (hz1 : z < 1)
    (hμ : IsCesaroLimit (nu e z) μ) : (μ.restrict Bs).map Dz = z • μ := by
  have hz : z ≠ ∞ := ne_top_of_lt hz1
  have hp := nu_prob hR hS
  have : IsFiniteMeasure (z • μ) := μ.smul_finite hz
  have : IsFiniteMeasure ((μ.restrict Bs).map Dz) := inferInstance
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  rw [lintegral_map (by fun_prop) measurable_Dz, lintegral_smul_measure,
    ← lintegral_indicator measurableSet_Bs, smul_eq_mul, ← lintegral_const_mul _ (by fun_prop)]
  have e1 : ∀ x, Bs.indicator (fun x => (f (Dz x) : ℝ≥0∞)) x = (dzB f x : ℝ≥0∞) := fun x => by
    change _ = (((if x ∈ Bs then f (Dz x) else 0 : ℝ≥0)) : ℝ≥0∞)
    by_cases hx : x ∈ Bs <;> simp [hx]
  have e2 : ∀ x, z * (f x : ℝ≥0∞) = ((z.toNNReal • f : (ℤ → Bool) →ᵇ ℝ≥0) x : ℝ≥0∞) := fun x => by
    simp [ENNReal.coe_toNNReal hz]
  simp_rw [e1, e2]
  have key : ∀ n, ∫⁻ x, dzB f x ∂nu e z (n + 1) =
      ∫⁻ x, (z.toNNReal • f : (ℤ → Bool) →ᵇ ℝ≥0) x ∂nu e z n := fun n => by
    simp_rw [← e2]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_nu, lintegral_nu, pow_succ', mul_assoc]
    refine congrArg (fun F => z * (z ^ n * ((SS e z)⁻¹ * lam e z F))) ?_
    funext t
    refine Eq.trans ?_ (Ph_succ n (fun x => (f x : ℝ≥0∞)) t)
    refine congrArg (fun F => Ph (n + 1) F t) ?_
    funext x
    change (((if x ∈ Bs then f (Dz x) else 0 : ℝ≥0)) : ℝ≥0∞) = _
    split_ifs <;> simp
  exact le_antisymm (hμ.of_succ_le fun n => (key n).le) (hμ.of_le_succ fun n => (key n).ge)

open Classical in
lemma limit_smooth (hμ : IsCesaroLimit (nu e z) μ) : μ Xsᶜ = 0 := by
  have h1 : (Xsᶜ : Set (ℤ → Bool)) = ⋃ a : ℤ, ⋃ n : ℕ, {x | ¬ DB.Smooth (wd x a n)} := by
    ext x; simp [Xs]
  rw [h1, measure_iUnion_null_iff]
  intro a
  rw [measure_iUnion_null_iff]
  intro m
  have hc := OM.isClosed_wd a m fun w => ¬ DB.Smooth w
  let f : (ℤ → Bool) →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => if ¬ DB.Smooth (wd x a m) then 1 else 0,
      continuous_if (fun x hx => by
        change x ∈ frontier {x | ¬ DB.Smooth (wd x a m)} at hx
        rw [hc.frontier_eq] at hx; exact hx.elim) continuousOn_const continuousOn_const⟩
  have h2 := hμ.of_le (f := f) (g := 0) (ε := fun _ => 0) (by simp) fun n => by
    rw [lintegral_nu]
    have : Ph n (fun x => (f x : ℝ≥0∞)) = fun t => 0 * 1 := by
      funext t
      rw [Ph, zero_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      change (((if ¬ DB.Smooth (wd (zsh i (pad n t).1) a m) then 1 else 0 : ℝ≥0)) : ℝ≥0∞) = 0
      rw [ite_eq_right (not_not.mpr (zsh_mem_Xs (pad n t).2 i a m))]; rfl
    rw [this, lam_mul]; simp
  have h3 : ∫⁻ x, f x ∂μ = μ {x | ¬ DB.Smooth (wd x a m)} := by
    rw [← lintegral_indicator_one hc.1.measurableSet]
    refine lintegral_congr fun x => ?_
    change (((if ¬ DB.Smooth (wd x a m) then 1 else 0 : ℝ≥0)) : ℝ≥0∞) = _
    by_cases hx : DB.Smooth (wd x a m) <;> simp [hx]
  rw [← h3]
  simpa using h2

/-! ### Fixed laws -/

/-- The mean letter. -/
noncomputable def mean (μ : Measure (ℤ → Bool)) : ℝ := ∫ x, (val (x 0) : ℝ) ∂μ

/-- `B_h(x) = x_1 + ⋯ + x_h`. -/
def BB (h : ℕ) (x : ℤ → Bool) : ℕ := ∑ i ∈ Finset.range h, val (x (i + 1))

/-- `d_h(μ;b) = ∫ |B_h/h - b| dμ`. -/
noncomputable def dh (μ : Measure (ℤ → Bool)) (b : ℝ) (h : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |(BB h x : ℝ) / h - b| ∂μ

/-- A fixed law of mean `b`: a shift-invariant probability on the smooth hull with `Dμ = μ`. -/
structure FixedLaw (μ : Measure (ℤ → Bool)) (b : ℝ) : Prop where
  mem : μ ∈ MX
  fixed : Palm μ = μ
  mean_eq : mean μ = b

/-- A regular fixed law of mean `b`. -/
structure RegularFixedLaw (μ : Measure (ℤ → Bool)) (b : ℝ) : Prop extends FixedLaw μ b where
  regular : ∑' j : ℕ, dh μ b (2 ^ j) ≠ ∞

lemma mean_eq_freq (μ : Measure (ℤ → Bool)) [IsProbabilityMeasure μ] : mean μ = 1 + freq μ := by
  have hm : MeasurableSet {x : ℤ → Bool | x 0 = true} := measurableSet_two (fun a _ => a = true) 0 0
  have h : ∀ x : ℤ → Bool, (val (x 0) : ℝ) = 1 + {x : ℤ → Bool | x 0 = true}.indicator 1 x := by
    intro x
    by_cases hx : x 0 = true
    · simp [hx, val]; norm_num
    · simp [hx, val]
  simp_rw [mean, h]
  have hi : Integrable ({x : ℤ → Bool | x 0 = true}.indicator (1 : (ℤ → Bool) → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm
  rw [integral_add (integrable_const _) hi, integral_indicator_one hm, freq]
  simp

/-- `z = 1/b`. -/
noncomputable def zz (b : ℝ) : ℝ≥0∞ := (ENNReal.ofReal b)⁻¹

variable {b : ℝ}

lemma zz_lt_one (hb : 1 < b) : zz b < 1 := by
  rw [zz, ENNReal.inv_lt_one]; exact ENNReal.one_lt_ofReal.mpr hb

lemma zz_ne_zero : zz b ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top

lemma zz_toReal (hb : 1 < b) : (zz b).toReal = b⁻¹ := by
  rw [zz, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]

lemma limit_fixed [IsProbabilityMeasure μ] (hb : 1 < b) (hR : CondR e (zz b)) (hS : CondS e (zz b))
    (hμ : IsCesaroLimit (nu e (zz b)) μ) : FixedLaw μ b := by
  have hz1 := zz_lt_one hb
  have hz : zz b ≠ ∞ := ne_top_of_lt hz1
  have hD := limit_deriv hR hS hz1 hμ
  have hM : μ ∈ MX := ⟨inferInstance, limit_inv hS hz1 hμ, limit_smooth hμ⟩
  have hB : μ Bs = zz b := by
    have := congrArg (fun m : Measure (ℤ → Bool) => m Set.univ) hD
    simpa [Measure.map_apply measurable_Dz MeasurableSet.univ] using this
  have hP : Palm μ = μ := by
    rw [Palm, hD, hB, smul_smul, ENNReal.inv_mul_cancel zz_ne_zero hz, one_smul]
  refine ⟨hM, hP, ?_⟩
  have hk := MX.kac_real hM
  rw [hP, measureReal_def, hB, zz_toReal hb, ← mean_eq_freq] at hk
  have : b ≠ 0 := by linarith
  field_simp at hk
  exact hk

/-- **Theorem 1(a), existence.** If some type `e` satisfies (R) and (S) at `b > 1`, there is a
fixed law of mean `b` on the smooth hull. -/
theorem exists_fixed_law (hb : 1 < b) (hR : CondR e (zz b)) (hS : CondS e (zz b)) :
    ∃ μ, FixedLaw μ b := by
  have := nu_prob hR hS
  obtain ⟨μ, hp, hμ⟩ := exists_cesaro_limit (nu e (zz b))
  exact ⟨μ, limit_fixed hb hR hS hμ⟩

/-! ### The block estimate -/

/-- The centred letter sum. -/
def cs (b : ℝ) (w : List Bool) : ℝ := (w.map fun a => (val a : ℝ) - b).sum

lemma cs_append (u v : List Bool) : cs b (u ++ v) = cs b u + cs b v := by simp [cs]

lemma abs_cs_le (hb1 : 1 ≤ b) (hb2 : b ≤ 2) (w : List Bool) : |cs b w| ≤ w.length := by
  induction w with
  | nil => simp [cs]
  | cons a w ih =>
    have h : |(val a : ℝ) - b| ≤ 1 := by
      cases a <;> simp only [val_true, val_false] <;> rw [abs_le] <;> push_cast <;>
        constructor <;> linarith
    have : cs b (a :: w) = ((val a : ℝ) - b) + cs b w := by simp [cs]
    rw [this, length_cons]; push_cast
    linarith [abs_add_le ((val a : ℝ) - b) (cs b w)]

/-- The partial sums of a concatenation of blocks of length at most `K` stay within `K` of a step
function whose total variation is the sum of the absolute block sums. -/
lemma block_step (hb1 : 1 ≤ b) (hb2 : b ≤ 2) {K : ℕ} (B : List (List Bool))
    (hK : ∀ w ∈ B, w.length ≤ K) : ∃ Ψ : ℕ → ℝ, Ψ 0 = 0 ∧
      (∀ p ≤ B.flatten.length, |cs b (B.flatten.take p) - Ψ p| ≤ K) ∧
      ∀ M, ∑ p ∈ Finset.range M, |Ψ (p + 1) - Ψ p| ≤ (B.map fun w => |cs b w|).sum := by
  induction B with
  | nil => exact ⟨fun _ => 0, rfl, by simp [cs], by simp⟩
  | cons w B ih =>
    obtain ⟨Ψ, h0, h1, h2⟩ := ih fun u hu => hK u (by simp [hu])
    have hw := hK w (by simp)
    refine ⟨fun p => if p < w.length then 0 else cs b w + Ψ (p - w.length), ?_, ?_, ?_⟩
    · rcases w with _ | ⟨a, w⟩
      · simp [cs, h0]
      · simp
    · intro p hp
      simp only [flatten_cons, length_append] at hp ⊢
      split_ifs with h
      · rw [take_append_of_le_length h.le, sub_zero]
        refine (abs_cs_le hb1 hb2 _).trans ?_
        rw [length_take]; exact_mod_cast (by omega : min p w.length ≤ K)
      · push Not at h
        rw [take_append, take_of_length_le h, cs_append]
        have := h1 (p - w.length) (by omega)
        rwa [add_sub_add_left_eq_sub]
    · intro M
      set Θ : ℕ → ℝ := fun p => if p < w.length then 0 else cs b w + Ψ (p - w.length) with hΘ
      have e1 : ∀ p, Θ (w.length + p) = cs b w + Ψ p := fun p => by simp [hΘ]
      have e2 : ∑ p ∈ Finset.range w.length, |Θ (p + 1) - Θ p| ≤ |cs b w| := by
        rcases hl : w.length with _ | m
        · simp
        · rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
          · have a1 : Θ (m + 1) = cs b w := by have := e1 0; rwa [hl, add_zero, h0, add_zero] at this
            have a2 : Θ m = 0 := by simp only [hΘ]; rw [ite_eq_left (by omega)]
            rw [a1, a2, sub_zero]
          · intro p hp
            rw [Finset.mem_range] at hp
            simp only [hΘ]
            rw [ite_eq_left (by omega), ite_eq_left (by omega)]; simp
      calc ∑ p ∈ Finset.range M, |Θ (p + 1) - Θ p|
          ≤ ∑ p ∈ Finset.range (w.length + M), |Θ (p + 1) - Θ p| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ => abs_nonneg _
        _ = ∑ p ∈ Finset.range w.length, |Θ (p + 1) - Θ p| +
              ∑ p ∈ Finset.range M, |Ψ (p + 1) - Ψ p| := by
            rw [Finset.sum_range_add]
            congr 1
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [add_assoc, e1, e1, add_sub_add_left_eq_sub]
        _ ≤ _ := by
            rw [map_cons, sum_cons]; exact add_le_add e2 (h2 M)

/-- Differences at distance `h` cost at most `h` times the total variation. -/
lemma sum_shift_le {Ψ : ℕ → ℝ} {V : ℝ} (hV : ∀ M, ∑ p ∈ Finset.range M, |Ψ (p + 1) - Ψ p| ≤ V)
    (h N : ℕ) : ∑ i ∈ Finset.range N, |Ψ (i + 1 + h) - Ψ (i + 1)| ≤ h * V := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h1 : ∑ i ∈ Finset.range N, |Ψ (i + 1 + h + 1) - Ψ (i + 1 + h)| ≤ V := by
      refine le_trans ?_ (hV (1 + h + N))
      rw [Finset.sum_range_add]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 1 + h + i = i + 1 + h by ring]
    have h2 : ∑ i ∈ Finset.range N, |Ψ (i + 1 + (h + 1)) - Ψ (i + 1)| ≤
        ∑ i ∈ Finset.range N, (|Ψ (i + 1 + h + 1) - Ψ (i + 1 + h)| + |Ψ (i + 1 + h) - Ψ (i + 1)|) :=
      Finset.sum_le_sum fun i _ => by rw [← add_assoc]; exact abs_sub_le _ _ _
    rw [Finset.sum_add_distrib] at h2
    push_cast; linarith

lemma cs_wd (x : ℤ → Bool) (a : ℤ) (h : ℕ) :
    cs b (wd x (a + 1) h) = (BB h (zsh a x) : ℝ) - h * b := by
  induction h with
  | zero => simp [cs, BB, wd]
  | succ h ih =>
    rw [wd_succ, cs_append, ih, BB, BB, Finset.sum_range_succ]
    simp only [cs, map_cons, map_nil, sum_cons, sum_nil, zsh_apply]
    rw [show a + 1 + (h : ℤ) = (h : ℤ) + 1 + a by ring]; push_cast; ring

lemma BB_bound (hb1 : 1 ≤ b) (hb2 : b ≤ 2) {h : ℕ} (hh : 0 < h) (x : ℤ → Bool) :
    |(BB h x : ℝ) / h - b| ≤ 1 := by
  have h1 := abs_cs_le hb1 hb2 (wd x (0 + 1) h)
  rw [cs_wd, length_wd, zsh_zero] at h1
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  rw [show (BB h x : ℝ) / h - b = ((BB h x : ℝ) - h * b) / h by field_simp, abs_div,
    abs_of_pos hh', div_le_one hh']
  exact h1

/-- The window errors summed over one word cut into blocks. -/
lemma window_sum (hb1 : 1 ≤ b) (hb2 : b ≤ 2) {K h : ℕ} (hh : 0 < h) (x : ℤ → Bool)
    (B : List (List Bool)) (hK : ∀ w ∈ B, w.length ≤ K) {N : ℕ} (hx : wd x 0 N = B.flatten) :
    ∑ i ∈ Finset.range N, |(BB h (zsh i x) : ℝ) / h - b| ≤
      (B.map fun w => |cs b w|).sum + 2 * K / h * N + h := by
  obtain ⟨Ψ, -, h1, h2⟩ := block_step hb1 hb2 B hK
  have hN : B.flatten.length = N := by rw [← hx, length_wd]
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have htake : ∀ p ≤ N, B.flatten.take p = wd x 0 p := fun p hp => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [← hx, wd_add, take_append_of_le_length (by simp), take_of_length_le (by simp)]
  have hpt : ∀ i ∈ Finset.range N, |(BB h (zsh i x) : ℝ) / h - b| ≤
      (|Ψ (i + 1 + h) - Ψ (i + 1)| / h + 2 * K / h) + if N < i + 1 + h then 1 else 0 := by
    intro i _
    split_ifs with hi
    · have := BB_bound hb1 hb2 hh (zsh i x)
      have : (0 : ℝ) ≤ |Ψ (i + 1 + h) - Ψ (i + 1)| / h + 2 * K / h := by positivity
      linarith
    · push Not at hi
      have a1 := h1 (i + 1 + h) (by omega)
      have a2 := h1 (i + 1) (by omega)
      rw [htake _ hi, wd_add, cs_append] at a1
      rw [htake _ (by omega)] at a2
      rw [show (0 : ℤ) + ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring, cs_wd] at a1
      rw [show (BB h (zsh i x) : ℝ) / h - b = ((BB h (zsh i x) : ℝ) - h * b) / h by field_simp,
        abs_div, abs_of_pos hh', ← add_div, add_zero]
      gcongr
      rw [abs_le] at a1 a2 ⊢
      have := abs_le.mp (le_refl |Ψ (i + 1 + h) - Ψ (i + 1)|)
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, this.1, this.2]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  have b1 : (∑ i ∈ Finset.range N, |Ψ (i + 1 + h) - Ψ (i + 1)|) / h ≤
      (B.map fun w => |cs b w|).sum := by
    rw [div_le_iff₀' hh']; exact sum_shift_le h2 h N
  have b2 : ∑ i ∈ Finset.range N, (if N < i + 1 + h then (1 : ℝ) else 0) ≤ h := by
    rw [Finset.sum_boole]
    have : (Finset.range N).filter (fun i => N < i + 1 + h) ⊆ Finset.Ico (N - h) N := fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
    have := Finset.card_le_card this
    rw [Nat.card_Ico] at this
    exact_mod_cast this.trans (by omega)
  have b3 : ∑ _i ∈ Finset.range N, (2 * K / h : ℝ) = 2 * K / h * N := by simp [mul_comm]
  linarith

/-! ### Regularity -/

lemma L_le (n : ℕ) (t : IT) : L n t ≤ 2 ^ n := by
  induction n with
  | zero => simp [L_zero]
  | succ n ih =>
    have := length_E_le (t.2 n) (word n t)
    rw [L, word_succ_last, pow_succ]; rw [L] at ih; omega

lemma cs_word (k : ℕ) (t : IT) : cs b (word k t) = (L (k + 1) t : ℝ) - b * L k t := by
  have h : ∀ (c : Bool) (w : List Bool), cs b w = ((E c w).length : ℝ) - b * w.length := by
    intro c w
    induction w generalizing c with
    | nil => simp [cs, E]
    | cons a w ih =>
      have : cs b (a :: w) = ((val a : ℝ) - b) + cs b w := by simp [cs]
      rw [this, ih (!c)]; simp [E]; ring
  have e : L (k + 1) t = (E (t.2 k) (word k t)).length := by rw [L, word_succ_last]
  rw [e, h (t.2 k)]; rfl

lemma ofReal_list_sum (f : IT → ℝ) (hf : ∀ t, 0 ≤ f t) (l : List IT) :
    ENNReal.ofReal (l.map f).sum = (l.map fun t => ENNReal.ofReal (f t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [map_cons, sum_cons, map_cons, sum_cons, ← ih, ENNReal.ofReal_add (hf a)]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx; exact hf t

/-- The window errors on an `n`-tile, `n = k + m`. -/
lemma Ph_window (hb1 : 1 ≤ b) (hb2 : b ≤ 2) {h : ℕ} (hh : 0 < h) (k m : ℕ) (t : IT) :
    Ph (k + m) (fun x => ENNReal.ofReal |(BB h x : ℝ) / h - b|) t ≤
      ((desc m t).map (dev b k)).sum + ENNReal.ofReal (2 ^ (k + 1) / h) * L (k + m) t + h := by
  have h1 := window_sum hb1 hb2 (K := 2 ^ k) hh (pad (k + m) t).1 ((desc m t).map (word k))
    (fun w hw => by obtain ⟨u, -, rfl⟩ := List.mem_map.mp hw; exact L_le k u)
    (N := L (k + m) t) (by rw [wd_pad, word_desc]; rfl)
  rw [Ph, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_natCast]
  gcongr
  refine ENNReal.ofReal_add_le.trans ?_
  gcongr
  · rw [List.map_map, ofReal_list_sum ((fun w => |cs b w|) ∘ word k) fun t => abs_nonneg _]
    refine le_of_eq ?_
    congr 1
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp_apply, cs_word, dev]
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    push_cast
    rw [pow_succ, mul_comm (2 ^ k : ℝ) 2]

lemma continuous_BB (h : ℕ) (b : ℝ) : Continuous fun x => ENNReal.ofReal |(BB h x : ℝ) / h - b| := by
  have : Continuous fun x : ℤ → Bool => (BB h x : ℝ) := by
    simp only [BB, Nat.cast_sum]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_of_discreteTopology (f := fun a : Bool => (val a : ℝ))).comp
      (continuous_apply _)
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

/-- **The bound (1)**: `d_h(μ;b) ≤ D_k + 2^{k+1}/h`. -/
theorem dh_le [IsProbabilityMeasure μ] (hb : 1 < b) (hb2 : b ≤ 2) (hR : CondR e (zz b))
    (hS : CondS e (zz b)) (hμ : IsCesaroLimit (nu e (zz b)) μ) {h : ℕ} (hh : 0 < h) (k : ℕ)
    (hk : Dk e b (zz b) k ≠ ∞) :
    dh μ b h ≤ Dk e b (zz b) k + ENNReal.ofReal (2 ^ (k + 1) / h) := by
  have hz1 := zz_lt_one hb
  set c : ℝ≥0∞ := Dk e b (zz b) k + ENNReal.ofReal (2 ^ (k + 1) / h) with hc
  have hct : c ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hk, ENNReal.ofReal_ne_top⟩
  let f : (ℤ → Bool) →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (ENNReal.ofReal |(BB h x : ℝ) / h - b|).toNNReal,
      continuous_iff_continuousAt.mpr fun x => (ENNReal.tendsto_toNNReal ENNReal.ofReal_ne_top).comp
        (continuous_BB h b).continuousAt⟩
  have hf : ∀ x, (f x : ℝ≥0∞) = ENNReal.ofReal |(BB h x : ℝ) / h - b| := fun x =>
    ENNReal.coe_toNNReal ENNReal.ofReal_ne_top
  have hp := nu_prob hR hS
  have key : ∀ n, ∫⁻ x, f x ∂nu e (zz b) n ≤
      ∫⁻ x, (BoundedContinuousFunction.const (ℤ → Bool) c.toNNReal) x ∂nu e (zz b) n +
        ((h : ℝ≥0∞) * zz b ^ n + if n < k then 1 else 0) := by
    intro n
    have e1 : ∫⁻ x, (BoundedContinuousFunction.const (ℤ → Bool) c.toNNReal) x ∂nu e (zz b) n = c := by
      simp [ENNReal.coe_toNNReal hct]
    rw [e1]
    by_cases hn : n < k
    · rw [ite_eq_left hn]
      calc ∫⁻ x, f x ∂nu e (zz b) n ≤ ∫⁻ _, 1 ∂nu e (zz b) n := lintegral_mono fun x => by
            rw [hf]; exact ENNReal.ofReal_le_one.mpr (BB_bound hb.le hb2 hh x)
        _ = 1 := by simp
        _ ≤ _ := le_add_self.trans le_add_self
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      rw [ite_eq_right hn, add_zero, lintegral_nu]
      simp_rw [hf]
      calc zz b ^ (k + m) * ((SS e (zz b))⁻¹ * lam e (zz b)
              (Ph (k + m) fun x => ENNReal.ofReal |(BB h x : ℝ) / h - b|))
          ≤ zz b ^ (k + m) * ((SS e (zz b))⁻¹ * (lam e (zz b)
              (fun t => ((desc m t).map (dev b k)).sum) + ENNReal.ofReal (2 ^ (k + 1) / h) *
                lam e (zz b) (fun t => (L (k + m) t : ℝ≥0∞)) + h * SS e (zz b))) := by
            gcongr
            rw [← lam_one, ← lam_mul, ← lam_mul, ← lam_add, ← lam_add]
            exact lam_mono fun t => by rw [mul_one]; exact Ph_window hb.le hb2 hh k m t
        _ = zz b ^ k * ((SS e (zz b))⁻¹ * (zz b ^ m * lam e (zz b)
              (fun t => ((desc m t).map (dev b k)).sum))) + ENNReal.ofReal (2 ^ (k + 1) / h) *
              (zz b ^ (k + m) * ((SS e (zz b))⁻¹ * lam e (zz b) (fun t => (L (k + m) t : ℝ≥0∞)))) +
              h * zz b ^ (k + m) * ((SS e (zz b))⁻¹ * SS e (zz b)) := by rw [pow_add]; ring
        _ = c + h * zz b ^ (k + m) := by
            rw [lam_kids_iter hR, nu_const hR hS, ENNReal.inv_mul_cancel SS_ne_zero hS, mul_one,
              mul_one, ← tsum_qrow, hc, Dk]
        _ ≤ _ := le_rfl
  have herr : ∑' n, ((h : ℝ≥0∞) * zz b ^ n + if n < k then 1 else 0) ≠ ∞ := by
    rw [_root_.tsum_add]
    refine ENNReal.add_ne_top.mpr ⟨tsum_err (ENNReal.natCast_ne_top h) hz1, ?_⟩
    rw [tsum_eq_sum (s := Finset.range k) fun n hn => ite_eq_right (by simpa using hn)]
    exact (ENNReal.sum_lt_top.mpr fun n _ => by split_ifs <;> simp).ne
  have := hμ.of_le herr key
  simp_rw [hf] at this
  simpa [dh, ENNReal.coe_toNNReal hct] using this

lemma tsum_half (F : ℕ → ℝ≥0∞) : ∑' l : ℕ, F l = ∑' m, F (2 * m) + ∑' m, F (2 * m + 1) :=
  (tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable).symm

/-- **Theorem 1(a).** (R), (S) and (V) at `b > 1` give a regular fixed law of mean `b`. -/
theorem exists_regular_fixed_law (hb : 1 < b) (hR : CondR e (zz b)) (hS : CondS e (zz b))
    (hV : CondV e b (zz b)) : ∃ μ, RegularFixedLaw μ b := by
  have := nu_prob hR hS
  obtain ⟨μ, hp, hμ⟩ := exists_cesaro_limit (nu e (zz b))
  have hF := limit_fixed hb hR hS hμ
  refine ⟨μ, hF, ?_⟩
  have hb2 : b ≤ 2 := by
    have h1 := (freq_mem_Icc (μ := μ)).2
    have h2 := mean_eq_freq μ
    rw [hF.mean_eq] at h2; linarith
  have hk : ∀ k, Dk e b (zz b) k ≠ ∞ := fun k =>
    ne_top_of_le_ne_top hV (_root_.le_tsum (fun k => Dk e b (zz b) k) k)
  have hle : ∀ l : ℕ, dh μ b (2 ^ l) ≤
      Dk e b (zz b) (l / 2) + ENNReal.ofReal (2 ^ (l / 2 + 1) / (2 ^ l : ℕ)) := fun l =>
    dh_le hb hb2 hR hS hμ (by positivity) _ (hk _)
  refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum hle)
  rw [_root_.tsum_add]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · rw [tsum_half]
    have e1 : ∀ m, 2 * m / 2 = m := fun m => by omega
    have e2 : ∀ m, (2 * m + 1) / 2 = m := fun m => by omega
    simp_rw [e1, e2]
    exact ENNReal.add_ne_top.mpr ⟨hV, hV⟩
  · have h1 : ∀ l : ℕ, ENNReal.ofReal (2 ^ (l / 2 + 1) / (2 ^ l : ℕ)) ≤
        2 * (2⁻¹ : ℝ≥0∞) ^ (l / 2) := by
      intro l
      have h2 : (2 : ℝ) ^ (l / 2 + 1) / (2 ^ l : ℕ) ≤ 2 * (2⁻¹) ^ (l / 2) := by
        push_cast
        rw [div_le_iff₀ (by positivity), pow_succ, inv_pow]
        have h3 : (2 : ℝ) ^ (l / 2) * 2 ^ (l / 2) ≤ 2 ^ l := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 : (0 : ℝ) < 2 ^ (l / 2) := by positivity
        calc (2 : ℝ) ^ (l / 2) * 2 = 2 * (2 ^ (l / 2))⁻¹ * (2 ^ (l / 2) * 2 ^ (l / 2)) := by
              field_simp
          _ ≤ _ := by gcongr
      refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum h1)
    rw [ENNReal.tsum_mul_left, tsum_half]
    have e1 : ∀ m, 2 * m / 2 = m := fun m => by omega
    have e2 : ∀ m, (2 * m + 1) / 2 = m := fun m => by omega
    simp_rw [e1, e2, ENNReal.tsum_geometric]
    have : (1 - 2⁻¹ : ℝ≥0∞)⁻¹ = 2 := by rw [ENNReal.one_sub_inv_two, inv_inv]
    rw [this]; norm_num

/-! ### Theorem 1 -/

/-- The imported Proposition 4.1, as the note states its conclusions: a regular biased fixed law
of mean `b` yields `Q` and `H` with (N1) and (N2). -/
def Proposition41 : Prop := ∀ (b : ℝ) (μ : Measure (ℤ → Bool)), 1 < b → b ≠ 3 / 2 →
  RegularFixedLaw μ b → ∃ Q H, Prop41 b (zz b) Q H

/-- **Theorem 1.** For `b > 1`, `b ≠ 3/2`, and given Proposition 4.1: a regular biased fixed law of
mean `b` exists iff some double satisfies (R), (S), (V) at `b`. Only `→` uses Proposition 4.1. -/
theorem theorem1 (h41 : Proposition41) (hb : 1 < b) (hb' : b ≠ 3 / 2) :
    (∃ μ, RegularFixedLaw μ b) ↔
      ∃ e : IT, e.1 = true ∧ CondR e (zz b) ∧ CondS e (zz b) ∧ CondV e b (zz b) := by
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨Q, H, h⟩ := h41 b μ hb hb' hμ
    exact converse h zz_ne_zero (zz_lt_one hb)
  · rintro ⟨e, -, hR, hS, hV⟩
    exact exists_regular_fixed_law hb hR hS hV

/-! ### Checks -/

-- tile lengths agree with the child recursion on a sample of types
#guard ((List.range 7).all fun n => [2, 3, 5].all fun p => [true, false].all fun a =>
  L (n + 1) (a, fun k => k % p == 0) =
    ((kidsI (a, fun k => k % p == 0)).map (L n)).sum)

end BFL
end Kol
