/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGSym
import KolakoskiCore.FGLim

/-!
# The symmetric law `ν` (`four-guess-dichotomy`, §0 and Lemma 1.5)

* `ext ν`: the fair run expansion of a law, a complement-invariant law with derivative `ν`;
* `MX_of_tendsto`, `tendsto_palm`: `MX` is weakly closed and the derivative is weakly continuous;
* `nu`: the law all of whose derivatives are complement-invariant; `eq_nu` (**Lemma 1.5**): it is
  the only one; `Palm_nu : Palm nu = nu`;
* `LL_eq_of_sym` (**Corollary 1.7**, first half): if every row limit is symmetric then `LL = {nu}`
  and `nu` is ergodic.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open OM (cpl cpl_cpl Dz_cpl)
open scoped ENNReal

variable {μ ν : Measure (ℤ → Bool)}

/-! ### The fair expansion -/

open Classical in
/-- The smooth lift with first letter `c`. -/
noncomputable def lf (c : Bool) (y : ℤ → Bool) : ℤ → Bool :=
  if h : y ∈ Xs then (exists_lift_Q h c).choose else fun _ => c

lemma lf_mem {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : lf c y ∈ Q c := by
  rw [lf, dite_eq_left h]; exact (exists_lift_Q h c).choose_spec.1

lemma Dz_lf {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : Dz (lf c y) = y := by
  rw [lf, dite_eq_left h]; exact (exists_lift_Q h c).choose_spec.2

lemma lf_Dz {x : ℤ → Bool} {c : Bool} (h : x ∈ Q c) : lf c (Dz x) = x :=
  have hX : Dz x ∈ Xs := Dz_mem_Xs h.1 h.2.1
  lift_unique (lf_mem hX c) h (Dz_lf hX c)

lemma measurable_lf (c : Bool) : Measurable (lf c) := by
  classical
  intro S hS
  have : lf c ⁻¹' S = Im S c ∪ (Xsᶜ ∩ {_y | (fun _ => c) ∈ S}) := by
    ext y
    by_cases h : y ∈ Xs
    · have h1 := mem_Im (A := S) (lf_mem h c)
      rw [Dz_lf h] at h1
      simp [h, h1]
    · have h1 : y ∉ Im S c := fun h' => h (Im_subset _ h')
      simp [h, h1, lf]
  rw [this]
  exact (measurableSet_Im hS c).union (measurableSet_Xs.compl.inter (MeasurableSet.const _))

/-- Second site of the first run. -/
noncomputable def lg (c : Bool) (y : ℤ → Bool) : ℤ → Bool := zsh 1 (lf c y)

lemma measurable_lg (c : Bool) : Measurable (lg c) := (measurable_zsh 1).comp (measurable_lf c)

lemma lf_step {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) :
    zsh (val (y 0)) (lf c y) = lf (!c) (zsh 1 y) := by
  obtain ⟨h1, h2⟩ := next_mem_Q (lf_mem h c)
  rw [Dz_lf h] at h1 h2
  rw [← h2, lf_Dz h1]

/-- Letter sets. -/
def Lt (b : Bool) : Set (ℤ → Bool) := {y | y 0 = b}

lemma measurableSet_Lt (b : Bool) : MeasurableSet (Lt b) := measurableSet_letter b

/-- The unnormalised fair expansion. -/
noncomputable def ext0 (ν : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (ν.map (lf false) + ν.map (lf true)) +
    ((ν.restrict (Lt true)).map (lg false) + (ν.restrict (Lt true)).map (lg true))

/-- The fair expansion. -/
noncomputable def ext (ν : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  (ext0 ν univ)⁻¹ • ext0 ν

lemma ext0_apply {S : Set (ℤ → Bool)} (hS : MeasurableSet S) : ext0 ν S =
    (ν (lf false ⁻¹' S) + ν (lf true ⁻¹' S)) +
      (ν (lg false ⁻¹' S ∩ Lt true) + ν (lg true ⁻¹' S ∩ Lt true)) := by
  simp only [ext0, add_apply]
  rw [Measure.map_apply (measurable_lf _) hS, Measure.map_apply (measurable_lf _) hS,
    Measure.map_apply (measurable_lg _) hS, Measure.map_apply (measurable_lg _) hS,
    Measure.restrict_apply (measurable_lg _ hS), Measure.restrict_apply (measurable_lg _ hS)]

lemma ext0_shift (hν : ν ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    ext0 ν (zsh 1 ⁻¹' S) = ext0 ν S := by
  have := MX.prob hν
  have hS1 := measurable_zsh 1 hS
  rw [ext0_apply hS1, ext0_apply hS]
  -- first sites split by the length of the run
  have a1 : ∀ c, ν (lf c ⁻¹' (zsh 1 ⁻¹' S)) =
      ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt false) + ν (lg c ⁻¹' S ∩ Lt true) := fun c => by
    rw [← measure_inter_add_sdiff _ (measurableSet_Lt false)]
    congr 1
    · refine measure_congr ?_
      filter_upwards [ae_Xs hν] with y hy
      refine and_congr_left fun (h0 : y 0 = false) => ?_
      have := lf_step hy c
      rw [h0] at this
      change zsh 1 (lf c y) ∈ S ↔ lf (!c) (zsh 1 y) ∈ S
      rw [← this]; simp [val]
    · congr 1; ext y; simp [Lt, lg]
  have a2 : ∀ c, ν (lg c ⁻¹' (zsh 1 ⁻¹' S) ∩ Lt true) =
      ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt true) := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hν] with y hy
    refine and_congr_left fun (h0 : y 0 = true) => ?_
    have := lf_step hy c
    rw [h0] at this
    change zsh 1 (zsh 1 (lf c y)) ∈ S ↔ lf (!c) (zsh 1 y) ∈ S
    rw [← this, zsh_zsh]; simp [val]
  have a3 : ∀ c, ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt false) + ν (zsh 1 ⁻¹' (lf (!c) ⁻¹' S) ∩ Lt true)
      = ν (lf (!c) ⁻¹' S) := fun c => by
    rw [← hν.2.1.measure_preimage (measurable_lf (!c) hS).nullMeasurableSet,
      ← measure_inter_add_sdiff (zsh 1 ⁻¹' (lf (!c) ⁻¹' S)) (measurableSet_Lt false)]
    congr 2; ext y; simp [Lt]
  rw [a1, a1, a2, a2]
  have b1 := a3 false
  have b2 := a3 true
  simp only [Bool.not_false, Bool.not_true] at b1 b2 ⊢
  rw [← b1, ← b2]; ring

lemma ext0_univ (hν : ν ∈ MX) : ext0 ν univ ≠ 0 ∧ ext0 ν univ ≠ ∞ := by
  have := MX.prob hν
  rw [ext0_apply MeasurableSet.univ]
  simp only [preimage_univ, measure_univ]
  refine ⟨by simp, ?_⟩
  exact ENNReal.add_ne_top.mpr ⟨by simp, ENNReal.add_ne_top.mpr
    ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩

lemma ext_mem (hν : ν ∈ MX) : ext ν ∈ MX := by
  obtain ⟨h0, h1⟩ := ext0_univ hν
  refine ⟨⟨?_⟩, ⟨measurable_zsh 1, Measure.ext fun S hS => ?_⟩, ?_⟩
  · rw [ext, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]
  · rw [Measure.map_apply (measurable_zsh 1) hS, ext, smul_apply, smul_apply, ext0_shift hν hS]
  · rw [ext, smul_apply, smul_eq_mul, ext0_apply measurableSet_Xs.compl]
    have h : ∀ c, ν (lf c ⁻¹' Xsᶜ) = 0 := fun c =>
      measure_mono_null (t := Xsᶜ) (fun y hy h => hy (lf_mem h c).1) hν.2.2
    have h' : ∀ c, ν (lg c ⁻¹' Xsᶜ ∩ Lt true) = 0 := fun c =>
      measure_mono_null (t := Xsᶜ) (fun y hy h => hy.1 (zsh_mem_Xs (lf_mem h c).1 1)) hν.2.2
    rw [h, h, h', h']; simp

lemma lf_not {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : cpl (lf c y) = lf (!c) y := by
  have := lf_Dz (cpl_mem_Q (lf_mem h c))
  rw [Dz_cpl, Dz_lf h] at this; exact this.symm

lemma ext_cpl (hν : ν ∈ MX) : (ext ν).map cpl = ext ν := by
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply measurable_cpl' hS, ext, smul_apply, smul_apply,
    ext0_apply (measurable_cpl' hS), ext0_apply hS]
  have h1 : ∀ c, ν (lf c ⁻¹' (cpl ⁻¹' S)) = ν (lf (!c) ⁻¹' S) := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hν] with y hy
    change cpl (lf c y) ∈ S ↔ _; rw [lf_not hy]; rfl
  have h2 : ∀ c, ν (lg c ⁻¹' (cpl ⁻¹' S) ∩ Lt true) = ν (lg (!c) ⁻¹' S ∩ Lt true) := fun c => by
    refine measure_congr ?_
    filter_upwards [ae_Xs hν] with y hy
    refine and_congr_left fun _ => ?_
    change cpl (zsh 1 (lf c y)) ∈ S ↔ _; rw [OM.cpl_zsh, lf_not hy]; rfl
  rw [h1, h1, h2, h2]; simp only [Bool.not_false, Bool.not_true]
  rw [add_comm (ν (lf true ⁻¹' S)), add_comm (ν (lg true ⁻¹' S ∩ Lt true))]

lemma Palm_ext (hν : ν ∈ MX) : Palm (ext ν) = ν := by
  have := MX.prob hν
  obtain ⟨h0, h1⟩ := ext0_univ hν
  have key : ∀ S, MeasurableSet S → ext0 ν (Bs ∩ Dz ⁻¹' S) = 2 * ν S := fun S hS => by
    rw [ext0_apply (measurableSet_Bs.inter (measurable_Dz hS))]
    have e1 : ∀ c, ν (lf c ⁻¹' (Bs ∩ Dz ⁻¹' S)) = ν S := fun c => by
      refine measure_congr ?_
      filter_upwards [ae_Xs hν] with y hy
      change (lf c y ∈ Bs ∧ Dz (lf c y) ∈ S) ↔ y ∈ S
      rw [Dz_lf hy, mem_Bs_iff]; exact and_iff_right (lf_mem hy c).2.1
    have e2 : ∀ c, ν (lg c ⁻¹' (Bs ∩ Dz ⁻¹' S) ∩ Lt true) = 0 := fun c => by
      refine measure_mono_null (t := Xsᶜ) (fun y hy hX => ?_) hν.2.2
      obtain ⟨⟨h3, -⟩, h4⟩ := hy
      have h4 : y 0 = true := h4
      have hQ := lf_mem hX c
      have h3 : IsRS (zsh 1 (lf c y)) 0 := mem_Bs_iff.mp h3
      rw [isRS_zsh] at h3
      refine h3 ?_
      have : Dz (lf c y) 0 = true := by rw [Dz_lf hX, h4]
      simpa [Dz] using this
    rw [e1, e1, e2, e2]; ring
  refine Measure.ext fun S hS => ?_
  have k1 := key univ MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at k1
  rw [Palm_apply _ hS, ext, smul_apply, smul_apply, key S hS, k1, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), inv_inv]
  calc ext0 ν univ * 2⁻¹ * ((ext0 ν univ)⁻¹ * (2 * ν S))
      = (ext0 ν univ * (ext0 ν univ)⁻¹) * (2⁻¹ * 2) * ν S := by ring
    _ = ν S := by
      rw [ENNReal.mul_inv_cancel h0 h1, ENNReal.inv_mul_cancel (by simp) (by simp)]; simp

/-! ### Weak limits in `MX` -/

variable {ι : Type*} {L : Filter ι} [NeBot L] {m : ι → ProbabilityMeasure (ℤ → Bool)}
  {l : ProbabilityMeasure (ℤ → Bool)}

lemma isClopen_wd (a : ℤ) (n : ℕ) (p : List Bool → Prop) :
    IsClopen {x : ℤ → Bool | p (wd x a n)} := by
  have hf : Continuous fun x : ℤ → Bool => (fun i : Fin n => x (a + i)) :=
    continuous_pi fun i => continuous_apply _
  exact (isClopen_discrete {v : Fin n → Bool | p (List.ofFn v)}).preimage hf

/-- `MX` is weakly closed. -/
theorem MX_of_tendsto (h : Tendsto m L (𝓝 l)) (hm : ∀ i, (m i : Measure (ℤ → Bool)) ∈ MX) :
    (l : Measure (ℤ → Bool)) ∈ MX := by
  refine ⟨inferInstance, ⟨measurable_zsh 1, ?_⟩, ?_⟩
  · have : IsProbabilityMeasure ((l : Measure (ℤ → Bool)).map (zsh 1)) :=
      ⟨by rw [Measure.map_apply (measurable_zsh 1) MeasurableSet.univ]; simp⟩
    refine TwoSided.ext_of_segCylinder fun a n w => ?_
    have hc := TwoSided.isClopen_segCylinder a w
    have hm' := TwoSided.measurableSet_segCylinder a w
    rw [Measure.map_apply (measurable_zsh 1) hm']
    refine (measureReal_eq_measureReal_iff).mp ?_
    refine tendsto_nhds_unique (BD.tendsto_real h (hc.preimage (OM.continuous_zsh 1)))
      ((BD.tendsto_real h hc).congr fun i => ?_)
    rw [measureReal_def, measureReal_def, (hm i).2.1.measure_preimage hm'.nullMeasurableSet]
  · have : Xsᶜ ⊆ ⋃ q : ℤ × ℕ, {x | ¬ DB.Smooth (wd x q.1 q.2)} := by
      intro x hx
      simp only [Xs, mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨a, n, h⟩ := hx
      exact mem_iUnion.mpr ⟨(a, n), h⟩
    refine measure_mono_null this (measure_iUnion_null fun q => ?_)
    have h1 := BD.tendsto_real h (isClopen_wd q.1 q.2 fun w => ¬ DB.Smooth w)
    have h0 : ∀ i, (m i : Measure (ℤ → Bool)).real {x | ¬ DB.Smooth (wd x q.1 q.2)} = 0 :=
      fun i => (measureReal_eq_zero_iff).mpr
        (measure_mono_null (t := Xsᶜ) (fun x hx (hX : x ∈ Xs) => hx (hX _ _)) (hm i).2.2)
    simp only [h0] at h1
    exact (measureReal_eq_zero_iff).mp (tendsto_nhds_unique h1 tendsto_const_nhds)

/-- The derivative is weakly continuous on `MX`. -/
theorem tendsto_palm (h : Tendsto m L (𝓝 l)) (hm : ∀ i, (m i : Measure (ℤ → Bool)) ∈ MX) :
    ∃ (l' : ProbabilityMeasure (ℤ → Bool)) (m' : ι → ProbabilityMeasure (ℤ → Bool)),
      (l' : Measure (ℤ → Bool)) = Palm l ∧ (∀ i, (m' i : Measure (ℤ → Bool)) = Palm (m i)) ∧
        Tendsto m' L (𝓝 l') := by
  have hl := MX_of_tendsto h hm
  refine ⟨⟨Palm l, MX.prob (MX.palm_mem hl)⟩, fun i => ⟨Palm (m i), MX.prob (MX.palm_mem (hm i))⟩,
    rfl, fun _ => rfl, ?_⟩
  refine TwoSided.tendsto_iff_forall_segCylinder.mpr fun a n w => ?_
  have hc := TwoSided.isClopen_segCylinder a w
  have hms := TwoSided.measurableSet_segCylinder a w
  have hB : (l : Measure (ℤ → Bool)).real Bs ≠ 0 := by
    rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hl, measure_ne_top _ _⟩
  have h2 := ((BD.tendsto_real h OM.isClopen_Bs).inv₀ hB).mul
    (BD.tendsto_real h (OM.isClopen_Bs.inter (hc.preimage OM.continuous_Dz)))
  simp only [← Palm_real _ hms] at h2
  exact NNReal.tendsto_coe.mp h2

theorem tendsto_palm_iter (j : ℕ) (h : Tendsto m L (𝓝 l))
    (hm : ∀ i, (m i : Measure (ℤ → Bool)) ∈ MX) :
    ∃ (l' : ProbabilityMeasure (ℤ → Bool)) (m' : ι → ProbabilityMeasure (ℤ → Bool)),
      (l' : Measure (ℤ → Bool)) = Palm^[j] l ∧
      (∀ i, (m' i : Measure (ℤ → Bool)) = Palm^[j] (m i)) ∧ Tendsto m' L (𝓝 l') := by
  induction j generalizing m l with
  | zero => exact ⟨l, m, rfl, fun _ => rfl, h⟩
  | succ j ih =>
    obtain ⟨l1, m1, e1, e2, h1⟩ := tendsto_palm h hm
    obtain ⟨l2, m2, e3, e4, h2⟩ := ih h1 fun i => by rw [e2]; exact MX.palm_mem (hm i)
    refine ⟨l2, m2, by rw [e3, e1, Function.iterate_succ_apply], fun i => ?_, h2⟩
    rw [e4, e2, Function.iterate_succ_apply]

/-! ### Existence and uniqueness -/

/-- All derivatives are complement-invariant. -/
def AllSym (μ : Measure (ℤ → Bool)) : Prop := ∀ j, (Palm^[j] μ).map cpl = Palm^[j] μ

theorem exists_nu : ∃ μ ∈ MX, AllSym μ := by
  obtain ⟨μ0, h0⟩ := LL_nonempty
  have h0 := LL_subset_MX h0
  have hM : ∀ n, ext^[n] μ0 ∈ MX := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [Function.iterate_succ_apply']; exact ext_mem ih
  have hP : ∀ j n, Palm^[j] (ext^[n + j] μ0) = ext^[n] μ0 := fun j => by
    induction j with
    | zero => intro n; rfl
    | succ j ih =>
      intro n
      rw [Function.iterate_succ_apply, ← add_assoc, Function.iterate_succ_apply', Palm_ext (hM _),
        ih]
  let m : ℕ → ProbabilityMeasure (ℤ → Bool) := fun n => ⟨ext^[n] μ0, MX.prob (hM n)⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨l, -, hl⟩ := isCompact_univ.ultrafilter_le_nhds (U.map m) (by simp)
  have hl : Tendsto m U (𝓝 l) := hl
  refine ⟨l, MX_of_tendsto hl hM, fun j => ?_⟩
  obtain ⟨l', m', e1, e2, h'⟩ := tendsto_palm_iter j hl hM
  rw [← e1]
  have : IsProbabilityMeasure ((l' : Measure (ℤ → Bool)).map cpl) :=
    ⟨by rw [Measure.map_apply measurable_cpl' MeasurableSet.univ]; simp⟩
  refine TwoSided.ext_of_segCylinder fun a n w => ?_
  have hc := TwoSided.isClopen_segCylinder a w
  have hms := TwoSided.measurableSet_segCylinder a w
  rw [Measure.map_apply measurable_cpl' hms]
  refine (measureReal_eq_measureReal_iff).mp ?_
  refine tendsto_nhds_unique (BD.tendsto_real h' (hc.preimage OM.continuous_cpl))
    ((BD.tendsto_real h' hc).congr' ?_)
  filter_upwards [Ultrafilter.of_le (atTop : Filter ℕ) (eventually_ge_atTop (j + 1))] with i hi
  obtain ⟨n, rfl⟩ : ∃ n, i = (n + 1) + j := ⟨i - (j + 1), by omega⟩
  have e : (m' (n + 1 + j) : Measure (ℤ → Bool)) = ext (ext^[n] μ0) := by
    rw [e2]; exact (hP j (n + 1)).trans (Function.iterate_succ_apply' _ _ _)
  rw [e, measureReal_def, measureReal_def, ← Measure.map_apply measurable_cpl' hms, ext_cpl (hM n)]

lemma pl_of_allSym (hμ : μ ∈ MX) (hs : AllSym μ) (m : ℕ) (u : Fin m → Fin 3) (c : Bool) :
    pl μ m u c = (1 / 3) ^ m / 2 := by
  have := MX.prob hμ
  have h1 := cor_2_6 hμ hs m u
  have h2 := pm_eq (μ := μ) m u
  have h3 := pl_symm (ν := μ) (hs 0) m u false
  simp only [Bool.not_false] at h3
  cases c <;> linarith

/-- **Uniqueness.** Two laws with the same address-letter tables are equal. -/
theorem eq_of_pl (hμ : μ ∈ MX) (hν : ν ∈ MX) (h : ∀ m u c, pl μ m u c = pl ν m u c) : μ = ν := by
  classical
  have := MX.prob hμ
  have := MX.prob hν
  refine TwoSided.ext_of_segCylinder fun a n w => ?_
  set S := TwoSided.segCylinder a w
  have hS : MeasurableSet S := TwoSided.measurableSet_segCylinder a w
  refine (measureReal_eq_measureReal_iff).mp ?_
  set R := a.natAbs + n with hR
  -- good labels at depth `m`
  let J : (m : ℕ) → Finset ((Fin m → Fin 3) × Bool) := fun m => Finset.univ.filter fun q =>
    ∃ x ∈ Xs, addr m x = q.1 ∧ x 0 = q.2 ∧ x ∉ Short m R ∧ x ∈ S
  let T : ℕ → Set (ℤ → Bool) := fun m => {x | (addr m x, x 0) ∈ J m}
  have hT : ∀ m, MeasurableSet (T m) := fun m =>
    ((measurable_addr m).prodMk (measurable_pi_apply 0)) (J m).measurableSet
  have key : ∀ m x, x ∈ Xs → x ∉ Short m R → (x ∈ S ↔ x ∈ T m) := by
    intro m x hx hs
    simp only [T, J, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨x, hx, rfl, rfl, hs, h⟩, ?_⟩
    rintro ⟨y, hy, h1, h2, -, h4⟩
    have := (addr_eq m hx hy h1.symm).2.2
    simp only [Short, Set.mem_ofPred_eq, not_or, not_lt] at hs
    simp only [S, TwoSided.mem_segCylinder] at h4 ⊢
    intro i
    have hi := i.2
    have h5 := this (a + i) (by omega) (by omega)
    rw [h2] at h5
    rw [← h4 i]; exact (Bool.xor_left_inj).mp h5
  have est : ∀ {μ : Measure (ℤ → Bool)}, μ ∈ MX → ∀ m,
      |μ.real S - μ.real (T m)| ≤ μ.real (Short m R) := fun {μ} hμ m => by
    have := MX.prob hμ
    refine (abs_measureReal_sub_le_measureReal_symmDiff hS.nullMeasurableSet
      (hT m).nullMeasurableSet).trans ?_
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_Xs hμ] with x hx h1
    by_contra h2
    have := key m x hx h2
    rcases h1 with h1 | h1
    · exact h1.2 (this.mp h1.1)
    · exact h1.2 (this.mpr h1.1)
  have hTe : ∀ m, μ.real (T m) = ν.real (T m) := fun m => by
    have : ∀ {μ : Measure (ℤ → Bool)}, μ ∈ MX → μ.real (T m) = ∑ q ∈ J m, pl μ m q.1 q.2 :=
      fun {μ} hμ => by
        have := MX.prob hμ
        have e : T m = ⋃ q ∈ J m, {x | addr m x = q.1 ∧ x 0 = q.2} := by
          ext x; simp only [T, mem_iUnion, Set.mem_ofPred_eq, exists_prop]
          exact ⟨fun h => ⟨_, h, rfl, rfl⟩, fun ⟨q, h, h1, h2⟩ => by rw [h1, h2]; exact h⟩
        rw [e, measureReal_biUnion_finset]
        · rfl
        · rintro q _ q' _ hq
          refine disjoint_left.mpr fun x h1 h2 => hq ?_
          exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
        · exact fun q _ => (measurableSet_addr m q.1).inter (measurableSet_letter q.2)
    rw [this hμ, this hν]; exact Finset.sum_congr rfl fun q _ => h m q.1 q.2
  have hlim := (tendsto_short hμ R).add (tendsto_short hν R)
  rw [add_zero] at hlim
  have : |μ.real S - ν.real S| ≤ 0 := ge_of_tendsto' hlim fun m => by
    have h1 := abs_le.mp (est hμ m)
    have h2 := abs_le.mp (est hν m)
    rw [hTe m] at h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- **The symmetric law `ν`.** -/
noncomputable def nu : Measure (ℤ → Bool) := exists_nu.choose

lemma nu_mem : nu ∈ MX := exists_nu.choose_spec.1
lemma nu_allSym : AllSym nu := exists_nu.choose_spec.2
instance : IsProbabilityMeasure nu := MX.prob nu_mem

/-- **Lemma 1.5.** The only law with all derivatives complement-invariant is `ν`. -/
theorem eq_nu (hμ : μ ∈ MX) (hs : AllSym μ) : μ = nu :=
  eq_of_pl hμ nu_mem fun m u c => by
    rw [pl_of_allSym hμ hs, pl_of_allSym nu_mem nu_allSym]

lemma AllSym.palm (h : AllSym μ) : AllSym (Palm μ) := fun j => by
  rw [← Function.iterate_succ_apply]; exact h (j + 1)

/-- `ν` is a fixed point of the derivative. -/
theorem Palm_nu : Palm nu = nu := eq_nu (MX.palm_mem nu_mem) nu_allSym.palm

lemma iterate_Palm_nu (j : ℕ) : Palm^[j] nu = nu := Function.iterate_fixed Palm_nu j

/-- **Corollary 1.7, first half.** If every row limit is symmetric, the only row limit is `ν`, and
`ν` is ergodic. -/
theorem LL_eq_of_sym (h : ∀ μ ∈ LL, Sym μ) : LL = {nu} ∧ Ergodic (zsh 1) nu := by
  have h1 : ∀ μ ∈ LL, μ = nu := fun μ hμ => by
    refine eq_nu (LL_subset_MX hμ) fun j => ?_
    have hj : Palm^[j] μ ∈ LL := by
      induction j with
      | zero => exact hμ
      | succ j ih => rw [Function.iterate_succ_apply']; exact palm_mem_LL ih
    have := MX.prob (LL_subset_MX hj)
    exact (h _ hj).map_cpl (LL_subset_MX hj).2.1
  obtain ⟨μ0, h0⟩ := LL_nonempty
  have hnu : nu ∈ LL := h1 μ0 h0 ▸ h0
  refine ⟨Subset.antisymm (fun μ hμ => h1 μ hμ) (by rintro _ rfl; exact hnu), ?_⟩
  have hsn := h nu hnu
  refine Ergodic.of_preimage_eq nu_mem.2.1 fun B hB hi => ?_
  have hI : Inv B := ⟨hB, hi⟩
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hB0 : nu B = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hB0)
  left
  have hc := cnd_mem nu_mem hI hB0
  have hj : ∀ j, Palm^[j] (cnd nu B) ∈ MX ∧ Palm^[j] (cnd nu B) ≪ nu := fun j => by
    induction j with
    | zero => exact ⟨hc, cnd_ac B⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨MX.palm_mem ih.1, ?_⟩
      have := palm_ac ih.2 nu_mem ih.1
      rwa [Palm_nu] at this
  have e : cnd nu B = nu := eq_nu hc fun j => by
    have := MX.prob (hj j).1
    exact (hsn.ac (hj j).2).map_cpl (hj j).1.2.1
  have := cnd_compl (μ := nu) hB
  rw [e] at this; exact this

end FG
end Kol
