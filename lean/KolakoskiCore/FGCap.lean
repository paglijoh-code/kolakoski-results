/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGBias
import KolakoskiCore.FGThm

/-!
# Four-guess lists that read the class from the lower key

`Cap μ B`: for every `ε`, for all late `h` and then *all* `n = m + 3 ≥ h`, some four-guess list
depending on the `h`-key and on the older phases misses on `B` with mass at most `ε`.

* `Cap.union`: the class is read off the `h`-key; `Cap.iUnion`: countable unions;
* `OneSided.cap`: every one-sided set is captured (exhaustion over the sets of Step 2);
* `AA_small` (**(5a), first half**): `sup_{n ≥ h} A_{μ,h,n} → 0`.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open OM (cpl cpl_cpl)

variable {μ : Measure (ℤ → Bool)} {A B : Set (ℤ → Bool)}

/-- The sites missed by the list `T`. -/
def ms (h m : ℕ) (T : List Bool → (Fin m → Bool) → Finset V3) : Set (ℤ → Bool) :=
  {x | vv m x ∈ T (kz h x) (uu m x)}

/-- `B` is captured by four-guess lists. -/
def Cap (μ : Measure (ℤ → Bool)) (B : Set (ℤ → Bool)) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ h in atTop, ∀ m, h ≤ m + 3 →
    ∃ T : List Bool → (Fin m → Bool) → Finset V3, (∀ y u, (T y u).card = 4) ∧
      μ.real (B ∩ ms h m T) ≤ ε

lemma Cap.mono [IsFiniteMeasure μ] (h : Cap μ B) (hAB : A ⊆ B) : Cap μ A := fun ε hε => by
  filter_upwards [h ε hε] with i hi m hm
  obtain ⟨T, h1, h2⟩ := hi m hm
  exact ⟨T, h1, (measureReal_mono (inter_subset_inter_left _ hAB)).trans h2⟩

lemma cap_of_list (h : ∃ T : (m : ℕ) → (Fin m → Bool) → Finset V3, (∀ m u, (T m u).card = 4) ∧
    Tendsto (fun m => μ.real (B ∩ {x | vv m x ∈ T m (uu m x)})) atTop (𝓝 0)) : Cap μ B := by
  obtain ⟨T, h1, h2⟩ := h
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (h2.eventually_lt_const hε)
  filter_upwards [eventually_ge_atTop (M + 3)] with i hi m hm
  exact ⟨fun _ => T m, fun _ => h1 m, (hM m (by omega)).le⟩

/-- The class read off the `h`-key is wrong with mass `kerr μ B h`. -/
lemma exists_class [IsFiniteMeasure μ] (B : Set (ℤ → Bool)) (h : ℕ) :
    ∃ J : Set (List Bool), μ.real (B ∩ {x | kz h x ∉ J}) ≤ kerr μ B h ∧
      μ.real (Bᶜ ∩ {x | kz h x ∈ J}) ≤ kerr μ B h := by
  classical
  refine ⟨{y | μ.real (Bᶜ ∩ {x | kz h x = y}) < μ.real (B ∩ {x | kz h x = y})}, ?_, ?_⟩
  all_goals
    rw [← sum_kz (μ := μ) h, kerr]
    refine Finset.sum_le_sum fun y _ => ?_
  · by_cases hy : μ.real (Bᶜ ∩ {x | kz h x = y}) < μ.real (B ∩ {x | kz h x = y})
    · have : (B ∩ {x | kz h x ∉ {y | μ.real (Bᶜ ∩ {x | kz h x = y}) <
          μ.real (B ∩ {x | kz h x = y})}}) ∩ {x | kz h x = y} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h2⟩, h3⟩; rw [h3] at h2; exact h2 hy
      rw [this, measureReal_empty]; exact le_min measureReal_nonneg measureReal_nonneg
    · rw [min_eq_left (not_lt.mp hy)]
      exact measureReal_mono (inter_subset_inter_left _ inter_subset_left)
  · by_cases hy : μ.real (Bᶜ ∩ {x | kz h x = y}) < μ.real (B ∩ {x | kz h x = y})
    · rw [min_eq_right hy.le]
      exact measureReal_mono (inter_subset_inter_left _ inter_subset_left)
    · have : (Bᶜ ∩ {x | kz h x ∈ {y | μ.real (Bᶜ ∩ {x | kz h x = y}) <
          μ.real (B ∩ {x | kz h x = y})}}) ∩ {x | kz h x = y} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h2⟩, h3⟩; rw [h3] at h2; exact hy h2
      rw [this, measureReal_empty]; exact le_min measureReal_nonneg measureReal_nonneg

lemma Cap.union (hμ : μ ∈ MX) (hA : Inv A) (h1 : Cap μ A) (h2 : Cap μ B) : Cap μ (A ∪ B) := by
  classical
  have := MX.prob hμ
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  filter_upwards [h1 _ hε', h2 _ hε', (key_approx hμ hA).eventually_lt_const hε'] with h a1 a2 a3 m hm
  obtain ⟨T1, c1, m1⟩ := a1 m hm
  obtain ⟨T2, c2, m2⟩ := a2 m hm
  obtain ⟨J, j1, j2⟩ := exists_class (μ := μ) A h
  refine ⟨fun y => if y ∈ J then T1 y else T2 y, fun y u => ?_, ?_⟩
  · dsimp only; split_ifs
    · exact c1 y u
    · exact c2 y u
  · have hsub : (A ∪ B) ∩ ms h m (fun y => if y ∈ J then T1 y else T2 y) ⊆
        ((A ∩ ms h m T1) ∪ (B ∩ ms h m T2)) ∪
          ((A ∩ {x | kz h x ∉ J}) ∪ (Aᶜ ∩ {x | kz h x ∈ J})) := by
      rintro x ⟨hx, hx'⟩
      simp only [ms, mem_ofPred_eq] at hx'
      simp only [ms, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
      by_cases hJ : kz h x ∈ J
      · rw [ite_eq_left hJ] at hx'
        by_cases hA : x ∈ A <;> simp [hA, hJ, hx']
      · rw [ite_eq_right hJ] at hx'
        rcases hx with hx | hx <;> simp [hx, hJ, hx']
    refine (measureReal_mono hsub).trans ?_
    have u1 := measureReal_union_le (μ := μ) ((A ∩ ms h m T1) ∪ (B ∩ ms h m T2))
      ((A ∩ {x | kz h x ∉ J}) ∪ (Aᶜ ∩ {x | kz h x ∈ J}))
    have u2 := measureReal_union_le (μ := μ) (A ∩ ms h m T1) (B ∩ ms h m T2)
    have u3 := measureReal_union_le (μ := μ) (A ∩ {x | kz h x ∉ J}) (Aᶜ ∩ {x | kz h x ∈ J})
    linarith

lemma cap_empty : Cap μ (∅ : Set (ℤ → Bool)) :=
  cap_of_list (by
    obtain ⟨T, hT, -⟩ := exists_missed ∅ (by simp)
    exact ⟨fun _ _ => T, fun _ _ => hT, by simp⟩)

lemma inv_empty : Inv (∅ : Set (ℤ → Bool)) := ⟨.empty, rfl⟩

lemma Inv.iUnion {S : ℕ → Set (ℤ → Bool)} (h : ∀ n, Inv (S n)) : Inv (⋃ n, S n) :=
  .mk' (.iUnion fun n => (h n).1) fun x => by simp only [mem_iUnion, (h _).iff]

lemma Cap.iUnion (hμ : μ ∈ MX) {S : ℕ → Set (ℤ → Bool)} (hS : ∀ n, Inv (S n))
    (h : ∀ n, Cap μ (S n)) : Cap μ (⋃ n, S n) := by
  have := MX.prob hμ
  have hac : ∀ n, Inv (accumulate S n) ∧ Cap μ (accumulate S n) := fun n => by
    induction n with
    | zero => simpa [accumulate_zero_nat] using ⟨hS 0, h 0⟩
    | succ n ih => rw [accumulate_succ]; exact ⟨ih.1.union (hS _), Cap.union hμ ih.1 ih.2 (h _)⟩
  intro ε hε
  have ht : Tendsto (fun n => μ.real (accumulate S n)) atTop (𝓝 (μ.real (⋃ n, S n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp tendsto_measure_iUnion_accumulate
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt
    (show μ.real (⋃ n, S n) - ε / 2 < μ.real (⋃ n, S n) by linarith)).exists
  filter_upwards [(hac n).2 (ε / 2) (by positivity)] with i hi m hm
  obtain ⟨T, h1, h2⟩ := hi m hm
  refine ⟨T, h1, ?_⟩
  have hsub : accumulate S n ⊆ ⋃ n, S n := iUnion₂_subset fun k _ => subset_iUnion S k
  have hd : μ.real ((⋃ n, S n) \ accumulate S n) ≤ ε / 2 := by
    rw [measureReal_sdiff hsub (hac n).1.1]; linarith
  have : (⋃ n, S n) ∩ ms i m T ⊆ (accumulate S n ∩ ms i m T) ∪ ((⋃ n, S n) \ accumulate S n) := by
    rintro x ⟨a, b⟩
    by_cases hx : x ∈ accumulate S n
    · exact Or.inl ⟨hx, b⟩
    · exact Or.inr ⟨a, hx⟩
  refine (measureReal_mono this).trans ((measureReal_union_le _ _).trans ?_)
  linarith

/-- `exists_two_sided_split` inside a given one-sided set. -/
theorem split_in (hμ : μ ∈ MX) (hA : OneSided A) (h0 : μ A ≠ 0) :
    ∃ A' B, OneSided A' ∧ OneSided B ∧ A' ⊆ A ∧ μ A' ≠ 0 ∧ (A' ⊆ pull B ∨ A' ⊆ pull (pull B)) := by
  have hη := cnd_mem hμ hA.inv h0
  have hns : ¬ Sym (cnd μ A) := fun h => by
    have h7 := h A hA
    have := MX.prob hμ
    rw [cnd_apply hA.inv.meas, inter_self, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)] at h7
    exact one_ne_zero h7
  obtain ⟨A', B, h1, h2, h3, h4⟩ := exists_two_sided_split hη hns
  refine ⟨A ∩ A', B, hA.inter h1.inv, h2, inter_subset_left, ?_, ?_⟩
  · intro h5; apply h3; rw [cnd_apply hA.inv.meas, inter_comm, h5, mul_zero]
  · exact h4.imp inter_subset_right.trans inter_subset_right.trans

/-- **Every one-sided set is captured.** -/
theorem OneSided.cap (hμ : μ ∈ MX) (hA : OneSided A) : Cap μ A := by
  have := MX.prob hμ
  let C : Set (Set (ℤ → Bool)) := {S | S ⊆ A ∧ Inv S ∧ Cap μ S}
  let V : Set ℝ := (fun S => μ.real S) '' C
  have hne : V.Nonempty := ⟨_, ∅, ⟨empty_subset _, inv_empty, cap_empty⟩, rfl⟩
  have hbd : BddAbove V := ⟨1, by rintro _ ⟨S, -, rfl⟩; exact measureReal_le_one⟩
  obtain ⟨v, -, hv, hvV⟩ := exists_seq_tendsto_sSup hne hbd
  choose S hS hSv using hvV
  let U := ⋃ n, S n
  have hU : U ∈ C := ⟨iUnion_subset fun n => (hS n).1, Inv.iUnion fun n => (hS n).2.1,
    Cap.iUnion hμ (fun n => (hS n).2.1) fun n => (hS n).2.2⟩
  have hUs : sSup V ≤ μ.real U := le_of_tendsto' hv fun n => by
    rw [← hSv n]; exact measureReal_mono (subset_iUnion S n)
  have hrest : μ (A \ U) = 0 := by
    by_contra h0
    have hAU : OneSided (A \ U) := hA.inter hU.2.1.compl
    obtain ⟨A', B, h1, h2, h3, h4, h5⟩ := split_in hμ hAU h0
    have hc : Cap μ A' := cap_of_list (exists_list hμ h1 h2 h5)
    have hm : μ.real (U ∪ A') ≤ sSup V := le_csSup hbd ⟨_, ⟨union_subset hU.1
      (h3.trans sdiff_subset), hU.2.1.union h1.inv, hU.2.2.union hμ hU.2.1 hc⟩, rfl⟩
    have hd : Disjoint U A' := disjoint_left.mpr fun x hx hx' => (h3 hx').2 hx
    rw [measureReal_union hd h1.inv.meas] at hm
    have : 0 < μ.real A' := ENNReal.toReal_pos h4 (measure_ne_top _ _)
    linarith
  intro ε hε
  filter_upwards [hU.2.2 ε hε] with i hi m hm
  obtain ⟨T, t1, t2⟩ := hi m hm
  refine ⟨T, t1, ?_⟩
  have : A ∩ ms i m T ⊆ (U ∩ ms i m T) ∪ (A \ U) := by
    rintro x ⟨a, b⟩
    by_cases hx : x ∈ U
    · exact Or.inl ⟨hx, b⟩
    · exact Or.inr ⟨a, hx⟩
  refine (measureReal_mono this).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_def (s := A \ U), hrest, ENNReal.toReal_zero, add_zero]; exact t2

/-! ### The weighted error `A` -/

/-- `A_{μ,h,n} = Σ_y e_h(y)² F_{μ,n}(y)`, `n = m + 3`. -/
noncomputable def AA (μ : Measure (ℤ → Bool)) (h m : ℕ) : ℝ :=
  ∑ y ∈ KS h, eK y ^ 2 * FF μ h y m

lemma AA_nonneg (h m : ℕ) : 0 ≤ AA μ h m :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (FF_nonneg _ _ _)

lemma two_AA_le [IsFiniteMeasure μ] (h m : ℕ) : 2 * AA μ h m ≤ VV μ h := by
  rw [AA, VV, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have := two_FF_le (μ := μ) h y m
  nlinarith [sq_nonneg (eK y)]

lemma measurableSet_ms (h m : ℕ) (T : List Bool → (Fin m → Bool) → Finset V3) :
    MeasurableSet (ms h m T) := by
  classical
  have : ms h m T = ⋃ y ∈ KS h, ({x | kz h x = y} ∩
      ⋃ q ∈ (Finset.univ.filter fun q : (Fin m → Bool) × V3 => q.2 ∈ T y q.1),
        {x | (uu m x, vv m x) = q}) := by
    ext x
    simp only [ms, mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_filter, Finset.mem_univ,
      true_and, exists_prop]
    constructor
    · intro hx; exact ⟨_, kz_mem_KS h x, rfl, _, hx, rfl⟩
    · rintro ⟨y, -, rfl, q, hq, rfl⟩; exact hq
  rw [this]
  exact Finset.measurableSet_biUnion _ fun y _ => (measurableSet_kz_eq h y).inter
    (Finset.measurableSet_biUnion _ fun q _ => (measurable_uv m) (measurableSet_singleton q))

lemma AA_le [IsFiniteMeasure μ] (h m : ℕ) (T : List Bool → (Fin m → Bool) → Finset V3)
    (hT : ∀ y u, (T y u).card = 4) :
    AA μ h m ≤ ∫ x, (ms h m T).indicator (fun x => eK (kz h x) ^ 2) x ∂μ := by
  have e : (ms h m T).indicator (fun x => eK (kz h x) ^ 2) =
      fun x => ∑ y ∈ KS h, ({x | kz h x = y} ∩ {x | vv m x ∈ T y (uu m x)}).indicator
        (fun _ => eK y ^ 2) x := by
    classical
    funext x
    rw [Finset.sum_eq_single_of_mem (kz h x) (kz_mem_KS h x)]
    · simp [indicator_apply, ms]
    · intro y _ hy; exact indicator_of_notMem
        (fun h' : kz h x = y ∧ _ => hy h'.1.symm) _
  have hmeas : ∀ y, MeasurableSet ({x | kz h x = y} ∩ {x | vv m x ∈ T y (uu m x)}) := fun y =>
    (measurableSet_kz_eq h y).inter (measurableSet_ms h m fun _ => T y)
  rw [e, integral_finsetSum _ fun y _ => (integrable_const _).indicator (hmeas y), AA]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [integral_indicator (hmeas y), setIntegral_const, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (FF_le h y m (T y) (hT y)) (sq_nonneg _)

/-- **(5a), first half.** `lim_h sup_{n ≥ h} A_{μ,h,n} = 0`. -/
theorem AA_small (hμ : μ ∈ MX) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h in atTop, ∀ m, h ≤ m + 3 → AA μ h m ≤ ε := by
  have := MX.prob hμ
  obtain ⟨g, hgm, hgi, hgc, hg1, -, ht⟩ := exists_bias hμ
  have hp : OneSided {x | 0 < g x} := by
    refine ⟨.mk' (measurableSet_lt measurable_const hgm) fun x => ?_, fun x hx h => ?_⟩
    · simp only [mem_ofPred_eq, hgi]
    · simp only [mem_ofPred_eq, hgc] at hx h; linarith
  have hcap : Cap μ ({x | 0 < g x} ∪ cpl ⁻¹' {x | 0 < g x}) :=
    Cap.union hμ hp.inv (hp.cap hμ) (hp.cpl.cap hμ)
  have ht2 := ht.const_mul 2
  rw [mul_zero] at ht2
  filter_upwards [hcap (ε / 2) (by positivity), ht2.eventually_lt_const (half_pos hε)]
    with h h1 h2 m hm
  obtain ⟨T, hT, hle⟩ := h1 m hm
  refine (AA_le h m T hT).trans ?_
  set D := ({x | 0 < g x} ∪ cpl ⁻¹' {x | 0 < g x}) ∩ ms h m T
  have hDm : MeasurableSet D := (hp.inv.union hp.cpl.inv).1.inter (measurableSet_ms h m T)
  have i1 : Integrable (fun x => 2 * |eK (kz h x) - g x|) μ := by
    refine Integrable.of_bound ((continuous_abs.measurable.comp
      ((measurable_eK h).sub hgm)).const_mul 2).aestronglyMeasurable 4 (.of_forall fun x => ?_)
    have b1 := abs_le.mp (abs_eK (kz h x)); have b2 := abs_le.mp (hg1 x)
    rw [Real.norm_eq_abs, abs_mul, abs_two]
    have : |(|eK (kz h x) - g x|)| ≤ 2 := by rw [abs_abs, abs_le]; constructor <;> linarith
    linarith
  have i2 : Integrable (D.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hDm
  calc ∫ x, (ms h m T).indicator (fun x => eK (kz h x) ^ 2) x ∂μ
      ≤ ∫ x, (2 * |eK (kz h x) - g x| + D.indicator (fun _ => (1 : ℝ)) x) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun x => indicator_nonneg
          (fun _ _ => sq_nonneg _) _) (i1.add i2) (.of_forall fun x => ?_)
        have h0 : 0 ≤ 2 * |eK (kz h x) - g x| := by positivity
        have h3 := le_abs_self (eK (kz h x) ^ 2 - g x ^ 2)
        have h4 := sq_sub_sq_abs_le (abs_eK (kz h x)) (hg1 x)
        have h5 : g x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg1 x)
        change (ms h m T).indicator (fun x => eK (kz h x) ^ 2) x ≤
          2 * |eK (kz h x) - g x| + D.indicator (fun _ => (1 : ℝ)) x
        by_cases hx : x ∈ ms h m T
        · rw [indicator_of_mem hx]
          by_cases hD : x ∈ D
          · rw [indicator_of_mem hD]; linarith
          · rw [indicator_of_notMem hD]
            have : g x = 0 := by
              by_contra hne
              refine hD ⟨?_, hx⟩
              simp only [mem_union, mem_ofPred_eq, mem_preimage, hgc]
              rcases lt_or_gt_of_ne hne with h | h
              · right; linarith
              · left; exact h
            rw [this] at h3 h4 ⊢; norm_num at h3 h4 ⊢; linarith
        · rw [indicator_of_notMem hx]
          exact add_nonneg h0 (indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = 2 * ∫ x, |eK (kz h x) - g x| ∂μ + μ.real D := by
        rw [integral_add i1 i2, integral_const_mul, integral_indicator hDm]; simp
    _ ≤ ε := by linarith

end FG
end Kol
