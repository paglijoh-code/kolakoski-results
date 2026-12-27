/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGSym
import KolakoskiCore.FGKey

/-!
# Keys determine invariant sets, and one-sided sets predict the last phase

* `offset_uniform` (**Lemma 1.1(a)**): given the key, the offset is uniform, also on an invariant
  set;
* `key_approx`: the `n`-key decides an invariant set up to an error tending to `0`;
* `predictor` (**Step 1** of Theorem 1): on a one-sided set the last phase of the `n`-key is a
  function of the older symbols up to an error tending to `0`;
* `predictor_pull`: the same `t` levels up.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open OM (cpl cpl_cpl)
open scoped ENNReal

variable {μ : Measure (ℤ → Bool)} {A : Set (ℤ → Bool)}

/-- All words of length `n + 1`. -/
def KS (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin (n + 1) → Bool)).image List.ofFn

lemma mem_KS {n : ℕ} {y : List Bool} : y ∈ KS n ↔ y.length = n + 1 := by
  simp only [KS, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro h; exact ⟨fun i => y[i], by
      apply List.ext_getElem
      · simp [h]
      · intro i h1 h2; rw [List.getElem_ofFn]; rfl⟩

lemma kz_mem_KS (n : ℕ) (x : ℤ → Bool) : kz n x ∈ KS n := mem_KS.mpr (length_kz n x)

lemma measurableSet_kz_eq (n : ℕ) (y : List Bool) : MeasurableSet {x | kz n x = y} :=
  (isClopen_kz n y).isOpen.measurableSet

/-- Total mass by keys. -/
lemma sum_kz [IsFiniteMeasure μ] (n : ℕ) (T : Set (ℤ → Bool)) :
    ∑ y ∈ KS n, μ.real (T ∩ {x | kz n x = y}) = μ.real T := by
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict T) (KS n) (f := kz n)
    fun y _ => measurableSet_kz_eq n y
  have e : kz n ⁻¹' (KS n : Set (List Bool)) = univ := by
    ext x; simp [kz_mem_KS]
  rw [e, measureReal_restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [← h]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e2 : kz n ⁻¹' {y} = {x | kz n x = y} := rfl
  rw [e2, measureReal_restrict_apply (measurableSet_kz_eq n y), inter_comm]

/-! ### Uniform offsets -/

/-- Sites with key `y` at offset `j` in their tile. -/
def Of (n : ℕ) (y : List Bool) (j : ℕ) : Set (ℤ → Bool) := {x | kz n x = y} ∩ {x | tl n x = -(j : ℤ)}

lemma measurableSet_Of (n : ℕ) (y : List Bool) (j : ℕ) : MeasurableSet (Of n y j) :=
  (measurableSet_kz_eq n y).inter ((measurable_tl n) (measurableSet_singleton _))

lemma ln_int (n : ℕ) {x : ℤ → Bool} (hx : x ∈ Xs) : th n x - tl n x = Lty (kz n x) := by
  have := ln_eq n hx; unfold ln at this; exact_mod_cast this

/-- **Lemma 1.1(a).** On an invariant set the offsets are uniform given the key. -/
theorem offset_uniform (hμ : μ ∈ MX) (hA : Inv A) (n : ℕ) {y : List Bool} {j : ℕ} (hj : j < Lty y) :
    μ.real (A ∩ Of n y j) = μ.real (A ∩ Of n y 0) := by
  have := MX.prob hμ
  have hmp := mp_zsh hμ (-(j : ℤ))
  rw [measureReal_def, measureReal_def, ← hmp.measure_preimage
    (hA.meas.inter (measurableSet_Of n y 0)).nullMeasurableSet]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_Xs hμ] with x hx
  change (x ∈ A ∧ kz n x = y ∧ tl n x = -(j : ℤ)) ↔
    (zsh (-(j : ℤ)) x ∈ A ∧ kz n (zsh (-(j : ℤ)) x) = y ∧ tl n (zsh (-(j : ℤ)) x) = -((0 : ℕ) : ℤ))
  rw [hA.iff]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hz : tl n x ≤ -(j : ℤ) ∧ -(j : ℤ) < th n x := by
      have := tl_nonpos_th_pos n hx; omega
    rw [kz_zsh n hx hz, (tile_zsh n hx hz).1, h2]; exact ⟨h1, by simp⟩
  · have hw := zsh_mem_Xs hx (-(j : ℤ))
    set w := zsh (-(j : ℤ)) x
    have hx' : x = zsh j w := by simp [w, zsh_zsh]
    have hl := ln_int n hw
    rw [h1] at hl
    have hz : tl n w ≤ j ∧ (j : ℤ) < th n w := by omega
    rw [hx', kz_zsh n hw hz, (tile_zsh n hw hz).1, h2]; exact ⟨h1, by simp⟩

lemma sum_Of (hμ : μ ∈ MX) (T : Set (ℤ → Bool)) (n : ℕ) (y : List Bool) :
    μ.real (T ∩ {x | kz n x = y}) = ∑ j ∈ Finset.range (Lty y), μ.real (T ∩ Of n y j) := by
  have := MX.prob hμ
  have hf : Measurable fun x : ℤ → Bool => (-tl n x).toNat :=
    (measurable_of_countable fun z : ℤ => (-z).toNat).comp (measurable_tl n)
  have h := sum_measureReal_preimage_singleton (μ := μ.restrict (T ∩ {x | kz n x = y}))
    (Finset.range (Lty y)) (f := fun x => (-tl n x).toNat) fun j _ => hf (measurableSet_singleton j)
  have e1 : (μ.restrict (T ∩ {x | kz n x = y})).real
      ((fun x => (-tl n x).toNat) ⁻¹' (Finset.range (Lty y) : Set ℕ)) =
      μ.real (T ∩ {x | kz n x = y}) := by
    rw [measureReal_restrict_apply (hf (Finset.range (Lty y)).measurableSet), measureReal_def,
      measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_Xs hμ] with x hx
    refine and_iff_right_of_imp fun hxy => ?_
    have h1 := ln_int n hx
    have h2 := tl_nonpos_th_pos n hx
    rw [hxy.2] at h1
    simp only [mem_preimage, Finset.coe_range, mem_Iio]; omega
  rw [← e1, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [measureReal_restrict_apply (hf (measurableSet_singleton j)), measureReal_def, measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [ae_Xs hμ] with x hx
  have h2 := tl_nonpos_th_pos n hx
  change ((-tl n x).toNat = j ∧ x ∈ T ∧ kz n x = y) ↔ (x ∈ T ∧ kz n x = y ∧ tl n x = -(j : ℤ))
  constructor
  · rintro ⟨h5, h3, h4⟩; exact ⟨h3, h4, by omega⟩
  · rintro ⟨h3, h4, h5⟩; exact ⟨by omega, h3, h4⟩

/-- On an invariant set the mass of a key is `L` times the mass of one offset. -/
lemma mass_key (hμ : μ ∈ MX) (hA : Inv A) (n : ℕ) (y : List Bool) :
    μ.real (A ∩ {x | kz n x = y}) = Lty y * μ.real (A ∩ Of n y 0) := by
  rw [sum_Of hμ, Finset.sum_congr rfl fun j hj => offset_uniform hμ hA n (Finset.mem_range.mp hj),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### The key decides an invariant set -/

/-- Same key and same offset: the same word around the origin. -/
lemma same_tile (n : ℕ) {x y : ℤ → Bool} (hx : x ∈ Xs) (hy : y ∈ Xs) (h : kz n x = kz n y)
    (ht : tl n x = tl n y) {z : ℤ} (h1 : tl n x ≤ z) (h2 : z < th n x) : x z = y z := by
  have e1 := wd_tile n hx
  have e2 := wd_tile n hy
  have l1 := ln_int n hx
  have l2 := ln_int n hy
  rw [← h] at e2 l2
  have hth : th n y = th n x := by omega
  rw [← e2, hth, ← ht] at e1
  have hi : (z - tl n x).toNat < (th n x - tl n x).toNat := by omega
  have e3 := List.ofFn_injective e1
  have := congrFun e3 ⟨_, hi⟩
  have hz : tl n x + ((z - tl n x).toNat : ℤ) = z := by omega
  simpa only [hz] using this

open scoped symmDiff in
/-- An event is a window event up to small mass. -/
lemma exists_window [IsFiniteMeasure μ] (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Set (ℤ → Bool)) (R : ℕ), MeasurableSet G ∧ μ.real (A ∆ G) ≤ ε ∧
      ∀ x y : ℤ → Bool, (∀ z : ℤ, |z| < R → x z = y z) → (x ∈ G ↔ y ∈ G) := by
  obtain ⟨G, hG, hGε⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := μ) (isSetRing_measurableCylinders (α := fun _ : ℤ => Bool))
    ⟨{univ}, countable_singleton _, by
      rw [singleton_subset_iff]
      exact isSetAlgebra_measurableCylinders.univ_mem, by simp⟩
    generateFrom_measurableCylinders.symm hA (ε := ENNReal.ofReal ε)
    (by simpa using hε)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hG
  refine ⟨_, I.sup Int.natAbs + 1, MeasurableSet.cylinder I hS, ?_, fun x y h => ?_⟩
  · rw [symmDiff_comm]; exact ENNReal.toReal_le_of_le_ofReal hε.le hGε.le
  · rw [mem_cylinder, mem_cylinder]
    have : I.restrict x = I.restrict y := by
      funext z
      refine h z ?_
      have := Finset.le_sup (f := Int.natAbs) z.2
      rw [Int.abs_eq_natAbs]; exact_mod_cast Nat.lt_succ_of_le this
    rw [this]

/-- The error of the best guess for `A` from the `n`-key. -/
noncomputable def kerr (μ : Measure (ℤ → Bool)) (A : Set (ℤ → Bool)) (n : ℕ) : ℝ :=
  ∑ y ∈ KS n, min (μ.real (A ∩ {x | kz n x = y})) (μ.real (Aᶜ ∩ {x | kz n x = y}))

open scoped symmDiff in
/-- **The keys decide invariant sets in the limit.** -/
theorem key_approx (hμ : μ ∈ MX) (hA : Inv A) : Tendsto (kerr μ A) atTop (𝓝 0) := by
  have := MX.prob hμ
  have h0 : ∀ n, 0 ≤ kerr μ A n := fun n =>
    Finset.sum_nonneg fun _ _ => le_min measureReal_nonneg measureReal_nonneg
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨G, R, hGm, hG, hw⟩ := exists_window (μ := μ) hA.meas (show 0 < ε / 3 by positivity)
  have key : ∀ n, kerr μ A n ≤ μ.real (A ∆ G) + μ.real (Short n R) := fun n => by
    set T := A ∆ G ∪ Short n R
    refine le_trans ?_ (measureReal_union_le (A ∆ G) (Short n R))
    rw [← sum_kz (μ := μ) n (A ∆ G ∪ Short n R)]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [mass_key hμ hA, mass_key hμ hA.compl, ← mul_min_of_nonneg _ _ (Nat.cast_nonneg _),
      sum_Of hμ T, ← Finset.card_range (Lty y), ← nsmul_eq_mul, Finset.card_range,
      ← Finset.card_range (Lty y), ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [← offset_uniform hμ hA n (Finset.mem_range.mp hj),
      ← offset_uniform hμ hA.compl n (Finset.mem_range.mp hj)]
    have hdi : (∀ x ∈ Xs, x ∈ A → x ∈ Of n y j → x ∈ T) ∨
        (∀ x ∈ Xs, x ∈ Aᶜ → x ∈ Of n y j → x ∈ T) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨x, hx, xA, xO, xT⟩, x', hx', xA', xO', xT'⟩ := hcon
      simp only [T, mem_union, not_or, Short, Set.mem_ofPred_eq, not_lt, Set.mem_symmDiff] at xT xT'
      have : x ∈ G ↔ x' ∈ G := hw x x' fun z hz => by
        have hz' := abs_lt.mp hz
        exact same_tile n hx hx' (xO.1.trans xO'.1.symm) (xO.2.trans xO'.2.symm) (by omega)
          (by omega)
      have hA' : x' ∉ A := xA'
      tauto
    have hle : ∀ B : Set (ℤ → Bool), (∀ x ∈ Xs, x ∈ B → x ∈ Of n y j → x ∈ T) →
        μ.real (B ∩ Of n y j) ≤ μ.real (T ∩ Of n y j) := fun B hB => by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [ae_Xs hμ] with x hx h
      exact ⟨hB x hx h.1 h.2, h.2⟩
    rcases hdi with h | h
    · exact (min_le_left _ _).trans (hle _ h)
    · exact (min_le_right _ _).trans (hle _ h)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_short hμ R).eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity))
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 m)]
  linarith [key m, hM m hm]

/-! ### The predictor -/

/-- The symmetrised law. -/
noncomputable def sym (μ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (2⁻¹ : ℝ≥0∞) • (μ + μ.map cpl)

lemma sym_mem (hμ : μ ∈ MX) : sym μ ∈ MX := by
  have := MX.prob hμ
  refine ⟨⟨?_⟩, ⟨measurable_zsh 1, ?_⟩, ?_⟩
  · rw [sym, smul_apply, add_apply, Measure.map_apply measurable_cpl' MeasurableSet.univ]
    simp only [preimage_univ, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]; exact ENNReal.inv_mul_cancel (by simp) (by simp)
  · rw [sym, Measure.map_smul, Measure.map_add _ _ (measurable_zsh 1), hμ.2.1.map_eq,
      (mp_cpl hμ.2.1).map_eq]
    exact (measurable_zsh 1).aemeasurable
  · rw [sym, smul_apply, add_apply, Measure.map_apply measurable_cpl' measurableSet_Xs.compl]
    have : cpl ⁻¹' Xsᶜ = Xsᶜ := by ext x; simp [cpl_mem_Xs_iff]
    rw [this, hμ.2.2]; simp

lemma sym_real (hμ : μ ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    2 * (sym μ).real S = μ.real S + μ.real (cpl ⁻¹' S) := by
  have := MX.prob hμ
  rw [sym, measureReal_def, smul_apply, add_apply, Measure.map_apply measurable_cpl' hS,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [measureReal_def]

/-- **Step 1.** On a one-sided set the last phase of the key is a function of the older symbols, up
to an error tending to `0`. -/
theorem predictor (hμ : μ ∈ MX) (hA : OneSided A) : ∃ g : ℕ → List Bool → Bool,
    Tendsto (fun n => μ.real (A ∩ {x | ph (n + 1) x ≠ g n (kz n (DD x))})) atTop (𝓝 0) := by
  have := MX.prob hμ
  have hS := sym_mem hμ
  have := MX.prob hS
  let a : ℕ → List Bool → Bool → ℝ := fun n w b => μ.real (A ∩ {x | kz (n + 1) x = w ++ [b]})
  refine ⟨fun n w => decide (a n w false ≤ a n w true), ?_⟩
  have h1 := (key_approx hS hA.inv).comp (tendsto_add_atTop_nat 1)
  have h2 := h1.const_mul 2
  rw [mul_zero] at h2
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) h2
  set g : List Bool → Bool := fun w => decide (a n w false ≤ a n w true) with hg
  set E := A ∩ {x | ph (n + 1) x ≠ g (kz n (DD x))}
  change μ.real E ≤ 2 * kerr (sym μ) A (n + 1)
  rw [← sum_kz (μ := μ) (n + 1) E, kerr, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [mem_KS] at hy
  obtain ⟨w, b, rfl⟩ : ∃ w b, y = w ++ [b] :=
    ⟨y.dropLast, y.getLast (by rintro rfl; simp at hy), (List.dropLast_append_getLast _).symm⟩
  have hm := measurableSet_kz_eq (n + 1) (w ++ [b])
  have k1 := sym_real hμ (hA.inv.meas.inter hm)
  have k2 := sym_real hμ (hA.inv.meas.compl.inter hm)
  have k3 : a n w b ≤ 2 * (sym μ).real (A ∩ {x | kz (n + 1) x = w ++ [b]}) := by
    rw [k1]; exact le_add_of_nonneg_right measureReal_nonneg
  have k4 : a n w (!b) ≤ 2 * (sym μ).real (Aᶜ ∩ {x | kz (n + 1) x = w ++ [b]}) := by
    rw [k2]
    refine le_add_of_nonneg_of_le measureReal_nonneg (measureReal_mono fun x hx => ?_)
    refine ⟨hA.disj x hx.1, ?_⟩
    have h3 : kz (n + 1) x = w ++ [!b] := hx.2
    rw [kz_succ] at h3
    have h4 := List.append_inj' h3 rfl
    change kz (n + 1) (cpl x) = _
    rw [kz_cpl, h4.1]; simpa using h4.2
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_trans ?_ (min_le_min k3 k4)
  have hsub : ∀ x ∈ E ∩ {x | kz (n + 1) x = w ++ [b]}, x ∈ A ∧ kz (n + 1) x = w ++ [b] ∧ b ≠ g w :=
    fun x hx => by
      have h3 : kz (n + 1) x = w ++ [b] := hx.2
      refine ⟨hx.1.1, h3, ?_⟩
      have h5 : ph (n + 1) x ≠ g (kz n (DD x)) := hx.1.2
      rw [kz_succ] at h3
      have h4 := List.append_inj' h3 rfl
      rw [h4.1] at h5
      rwa [← (List.cons.inj h4.2).1]
  by_cases hb : b = g w
  · have : E ∩ {x | kz (n + 1) x = w ++ [b]} = ∅ :=
      eq_empty_of_forall_notMem fun x hx => (hsub x hx).2.2 hb
    rw [this, measureReal_empty]; exact le_min measureReal_nonneg measureReal_nonneg
  · have h6 : μ.real (E ∩ {x | kz (n + 1) x = w ++ [b]}) ≤ a n w b :=
      measureReal_mono fun x hx => ⟨(hsub x hx).1, (hsub x hx).2.1⟩
    refine le_min h6 (h6.trans ?_)
    revert hb; rw [hg]
    cases b
    · intro hb; have : a n w false ≤ a n w true := by simpa using hb
      exact this
    · intro hb; have : ¬ a n w false ≤ a n w true := by simpa using hb
      exact (not_le.mp this).le

/-! ### Going up -/

lemma Palm_real' (_ : μ ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (Palm μ).real S = (μ.real Bs)⁻¹ * μ.real (Bs ∩ Dz ⁻¹' S) := by
  rw [measureReal_def, Palm_apply μ hS, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl

/-- The law of the derived point is at most twice the derivative. -/
lemma DD_le (hμ : μ ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    μ.real (DD ⁻¹' S) ≤ 2 * (Palm μ).real S := by
  have := MX.prob hμ
  have hm := measurableSet_Bs.inter (measurable_Dz hS)
  have h1 : μ.real (DD ⁻¹' S) ≤ μ.real (Bs ∩ Dz ⁻¹' S ∪ zsh (-1) ⁻¹' (Bs ∩ Dz ⁻¹' S)) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs hμ] with x hx h
    have hr := isRS_hd (noTri_of_mem_Xs hx)
    have hst : st x = 0 ∨ st x = -1 := by unfold st; split_ifs <;> simp
    have hB : hd x ∈ Bs ∩ Dz ⁻¹' S := ⟨mem_Bs_iff.mpr hr, h⟩
    rcases hst with e | e
    · left; rwa [hd, e, zsh_zero] at hB
    · right; rwa [hd, e] at hB
  have h2 := (measureReal_union_le (μ := μ) (Bs ∩ Dz ⁻¹' S) (zsh (-1) ⁻¹' (Bs ∩ Dz ⁻¹' S)))
  have h3 : μ.real (zsh (-1) ⁻¹' (Bs ∩ Dz ⁻¹' S)) = μ.real (Bs ∩ Dz ⁻¹' S) := by
    rw [measureReal_def, (mp_zsh hμ (-1)).measure_preimage hm.nullMeasurableSet]; rfl
  have hB : 0 < μ.real Bs := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (MX.Bs_pos hμ) (measure_ne_top _ _)
  have h4 : μ.real (Bs ∩ Dz ⁻¹' S) ≤ (Palm μ).real S := by
    rw [Palm_real' hμ hS, ← div_eq_inv_mul, le_div_iff₀ hB]
    exact mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
  linarith

lemma measurableSet_wrong (g : ℕ → List Bool → Bool) (n : ℕ) :
    MeasurableSet {x : ℤ → Bool | ph (n + 1) x ≠ g n (kz n (DD x))} := by
  have e : {x : ℤ → Bool | ph (n + 1) x ≠ g n (kz n (DD x))} =
      {x | kz (n + 1) x ∈ {l : List Bool | ∀ w b, l = w ++ [b] → b ≠ g n w}} := by
    ext x; simp only [Set.mem_ofPred_eq, kz_succ]
    constructor
    · intro h w b e
      have h4 := List.append_inj' e rfl
      rw [← h4.1, ← (List.cons.inj h4.2).1]; exact h
    · intro h; exact h _ _ rfl
  rw [e]; exact measurableSet_kz _ _

/-- **Step 1, one level up.** -/
theorem predictor_pull {B : Set (ℤ → Bool)} (hμ : μ ∈ MX) (hB : MeasurableSet B)
    (g : ℕ → List Bool → Bool)
    (h : Tendsto (fun n => (Palm μ).real (B ∩ {x | ph (n + 1) x ≠ g n (kz n (DD x))}))
      atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (DD ⁻¹' (B ∩ {x | ph (n + 1) x ≠ g n (kz n (DD x))})))
      atTop (𝓝 0) := by
  have h2 := h.const_mul 2
  rw [mul_zero] at h2
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => DD_le hμ (hB.inter (measurableSet_wrong g n))) h2

end FG
end Kol
