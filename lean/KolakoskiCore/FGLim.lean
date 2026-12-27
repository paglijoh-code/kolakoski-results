/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
import KolakoskiCore.FGRow
import KolakoskiCore.BarrierDeriv
import KolakoskiCore.DekkingPair

/-!
# Row laws of `K` and their weak limits (`four-guess-dichotomy`, §1)

`rho r` is the uniform law on the sites of the row `I_r`, a law on two-sided words. `LL` is the set
of its weak limits.

* `Palm_rho`: `Palm (rho (r + 1)) = rho r`, exactly;
* `LL_subset_MX`: row limits are invariant laws on smooth words;
* `palm_mem_LL` (**Lemma 1.2(a)**): the derivative maps `LL` to itself;
* `rho_kz`: the key table of a row counts tiles by length.
-/

namespace Kol
namespace FG

open TT TZ Set MeasureTheory Filter Topology SymbolicDynamics
open OM (cpl)
open scoped ENNReal Classical

/-- The uniform law on the sites of row `r`. -/
noncomputable def rho (r : ℕ) : Measure (ℤ → Bool) :=
  (N r : ℝ≥0∞)⁻¹ • ∑ s ∈ row r, Measure.dirac (zsh s Kz)

lemma card_row (r : ℕ) : (row r).card = N r := by simp [row, N]

lemma N_real_pos (r : ℕ) : (0 : ℝ) < N r := by exact_mod_cast N_pos r

lemma rho_apply (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    rho r S = (N r : ℝ≥0∞)⁻¹ * ((row r).filter fun s : ℕ => zsh s Kz ∈ S).card := by
  rw [rho, smul_apply, sum_apply, smul_eq_mul]
  congr 1
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Measure.dirac_apply' _ hS, indicator_apply]; simp

lemma rho_real (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (rho r).real S = ((row r).filter fun s : ℕ => zsh s Kz ∈ S).card / N r := by
  rw [measureReal_def, rho_apply r hS, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, inv_mul_eq_div]

instance (r : ℕ) : IsProbabilityMeasure (rho r) := by
  constructor
  rw [rho_apply r MeasurableSet.univ]
  simp only [mem_univ, Finset.filter_true, card_row]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (N_pos r).ne') (ENNReal.natCast_ne_top _)

/-- The row law as a point of the space of probability measures. -/
noncomputable def rhoP (r : ℕ) : ProbabilityMeasure (ℤ → Bool) := ⟨rho r, inferInstance⟩

@[simp] lemma coe_rhoP (r : ℕ) : (rhoP r : Measure (ℤ → Bool)) = rho r := rfl

/-- **The weak limits of the row laws.** -/
def LL : Set (Measure (ℤ → Bool)) :=
  {μ | ∃ ν : ProbabilityMeasure (ℤ → Bool), (ν : Measure (ℤ → Bool)) = μ ∧
    MapClusterPt ν atTop rhoP}

lemma LL_iff {ν : ProbabilityMeasure (ℤ → Bool)} : (ν : Measure (ℤ → Bool)) ∈ LL ↔
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ Tendsto rhoP U (𝓝 ν) := by
  rw [← mapClusterPt_iff_ultrafilter]
  constructor
  · rintro ⟨ν', h, h'⟩
    rwa [← ProbabilityMeasure.toMeasure_injective h]
  · exact fun h => ⟨ν, rfl, h⟩

/-- Along every ultrafilter the row laws converge. -/
lemma exists_lim (U : Ultrafilter ℕ) : ∃ ν : ProbabilityMeasure (ℤ → Bool),
    Tendsto rhoP U (𝓝 ν) := by
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map rhoP) (by simp)
  exact ⟨ν, hν⟩

lemma LL_nonempty : LL.Nonempty := by
  obtain ⟨ν, hν⟩ := exists_lim (Ultrafilter.of atTop)
  exact ⟨ν, LL_iff.mpr ⟨_, Ultrafilter.of_le _, hν⟩⟩

/-- A row limit is a limit of clopen tables along an ultrafilter. -/
lemma LL_tables {μ : Measure (ℤ → Bool)} (h : μ ∈ LL) : ∃ U : Ultrafilter ℕ,
    (U : Filter ℕ) ≤ atTop ∧ ∀ S : Set (ℤ → Bool), IsClopen S →
      Tendsto (fun r => (rho r).real S) U (𝓝 (μ.real S)) := by
  obtain ⟨ν, rfl, h⟩ := h
  obtain ⟨U, hU, hν⟩ := LL_iff.mp (⟨ν, rfl, h⟩ : (ν : Measure (ℤ → Bool)) ∈ LL)
  exact ⟨U, hU, fun S hS => BD.tendsto_real hν hS⟩

lemma tendsto_N : Tendsto N atTop atTop :=
  tendsto_atTop_mono' _ (by
    filter_upwards [eventually_ge_atTop 3] with g hg
    have := Dek.N_ge (g - 3); rw [show g - 3 + 3 = g by omega] at this; exact this) tendsto_id

/-- Row laws are almost shift invariant. -/
lemma rho_shift (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    |(rho r).real (zsh 1 ⁻¹' S) - (rho r).real S| ≤ 1 / N r := by
  have hN := N_real_pos r
  rw [rho_real r (measurable_zsh 1 hS), rho_real r hS, ← sub_div, abs_div, abs_of_pos hN]
  refine div_le_div_of_nonneg_right ?_ hN.le
  have hc : ∀ (T : Set (ℤ → Bool)), (((row r).filter fun s : ℕ => zsh s Kz ∈ T).card : ℝ) =
      ∑ s ∈ Finset.Ico (u r) (u (r + 1)), T.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz) :=
    fun T => by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [indicator_apply]; simp
  rw [hc, hc]
  have e : ∀ s : ℕ, (zsh 1 ⁻¹' S).indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz) =
      S.indicator (1 : (ℤ → Bool) → ℝ) (zsh ((s + 1 : ℕ) : ℤ) Kz) := fun s => by
    simp only [indicator_apply, mem_preimage, zsh_zsh]; push_cast; rw [add_comm]; rfl
  simp only [e]
  rw [← Finset.sum_sub_distrib, Finset.sum_Ico_sub
    (fun s : ℕ => S.indicator (1 : (ℤ → Bool) → ℝ) (zsh (s : ℤ) Kz)) (u_lt_succ r).le]
  simp only [indicator_apply]
  split_ifs <;> simp

/-- **Row limits are invariant laws on smooth words.** -/
theorem LL_subset_MX : LL ⊆ MX := by
  intro μ hμ
  obtain ⟨U, hU, ht⟩ := LL_tables hμ
  have hp : IsProbabilityMeasure μ := by obtain ⟨ν, rfl, -⟩ := hμ; infer_instance
  have hN : Tendsto (fun r => (1 : ℝ) / N r) U (𝓝 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_N)).mono_left hU
  refine ⟨hp, ⟨measurable_zsh 1, ?_⟩, ?_⟩
  · have := hp
    have : IsProbabilityMeasure (μ.map (zsh 1)) :=
      ⟨by rw [Measure.map_apply (measurable_zsh 1) MeasurableSet.univ]; simp⟩
    refine TwoSided.ext_of_segCylinder fun a n w => ?_
    have hc := TwoSided.isClopen_segCylinder a w
    have hm := TwoSided.measurableSet_segCylinder a w
    rw [Measure.map_apply (measurable_zsh 1) hm]
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    have h1 := (ht _ (hc.preimage (OM.continuous_zsh 1))).sub (ht _ hc)
    have h2 := squeeze_zero_norm (fun r => by rw [Real.norm_eq_abs]; exact rho_shift r hm) hN
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  · have : Xsᶜ ⊆ ⋃ q : ℤ × ℕ, (fun x => wd x q.1 q.2) ⁻¹' {w | ¬ DB.Smooth w} := by
      intro x hx
      simp only [Xs, mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hx
      obtain ⟨a, n, h⟩ := hx
      exact mem_iUnion.mpr ⟨(a, n), h⟩
    refine measure_mono_null this (measure_iUnion_null fun q => ?_)
    have hc : IsClopen ((fun x : ℤ → Bool => wd x q.1 q.2) ⁻¹' {w | ¬ DB.Smooth w}) := by
      have hf : Continuous fun x : ℤ → Bool => (fun i : Fin q.2 => x (q.1 + i)) :=
        continuous_pi fun i => continuous_apply _
      exact (isClopen_discrete {v : Fin q.2 → Bool | ¬ DB.Smooth (List.ofFn v)}).preimage hf
    have h0 : ∀ r, (rho r).real ((fun x : ℤ → Bool => wd x q.1 q.2) ⁻¹' {w | ¬ DB.Smooth w}) = 0 := by
      intro r
      rw [rho_real r hc.isOpen.measurableSet, Finset.filter_false_of_mem, Finset.card_empty]
      · simp
      · intro s _ h; exact h (zsh_mem_Xs Kz_mem_Xs s q.1 q.2)
    have h1 := ht _ hc
    simp only [h0] at h1
    exact (measureReal_eq_zero_iff).mp (tendsto_nhds_unique h1 tendsto_const_nhds)

/-! ### The derivative -/

lemma P_lt_succ (a : ℕ) : P a < P (a + 1) := by rw [P_succ]; have := val_pos (k a); omega
lemma P_strictMono : StrictMono P := strictMono_nat_of_lt_succ P_lt_succ

/-- The run starts of `Kz` in row `r + 1` are the images of the cuts of row `r`. -/
lemma filter_Bs (r : ℕ) (S : Set (ℤ → Bool)) :
    (row (r + 1)).filter (fun s : ℕ => zsh s Kz ∈ Bs ∩ Dz ⁻¹' S) =
      ((row r).filter fun a : ℕ => zsh a Kz ∈ S).image P := by
  have key : ∀ a : ℕ, zsh ((P a : ℕ) : ℤ) Kz ∈ Bs ∧ Dz (zsh ((P a : ℕ) : ℤ) Kz) = zsh a Kz :=
    fun a => by
      rw [← (rs_Dz_nat a).1, mem_Bs_iff, isRS_zsh, zero_add, Dz_shift noTri_Kz isRS_Kz, Dz_Kz]
      exact ⟨isRS_rs noTri_Kz isRS_Kz a, rfl⟩
  ext s
  simp only [Finset.mem_filter, Finset.mem_image, row, Finset.mem_Ico, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    obtain ⟨a, ha1, ha2⟩ := exists_anc 1 s
    simp only [Function.iterate_one] at ha1 ha2
    have hs : s = P a := by
      by_contra hne
      rw [mem_Bs_iff, isRS_zsh, zero_add] at h3
      have hv : P (a + 1) = P a + val (k a) := P_succ a
      have h5 : k a = true := by
        cases h : k a
        · rw [h] at hv; simp at hv; omega
        · rfl
      rw [h5] at hv; simp at hv
      obtain rfl : s = P a + 1 := by omega
      refine h3 ?_
      rw [show ((P a + 1 : ℕ) : ℤ) - 1 = (P a : ℕ) by push_cast; ring, Kz_nat, Kz_nat]
      exact (k_eq_iff a).mpr h5
    subst hs
    rw [(key a).2] at h4
    rw [u_succ] at h1 h2
    refine ⟨a, ⟨⟨P_strictMono.le_iff_le.mp h1, P_strictMono.lt_iff_lt.mp h2⟩, h4⟩, rfl⟩
  · rintro ⟨a, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    rw [u_succ, u_succ (r + 1), (key a).2]
    exact ⟨⟨P_mono h1, P_strictMono h2⟩, (key a).1, h3⟩

lemma rho_Bs (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (rho (r + 1)).real (Bs ∩ Dz ⁻¹' S) =
      ((row r).filter fun a : ℕ => zsh a Kz ∈ S).card / N (r + 1) := by
  have h := congrArg Finset.card (filter_Bs r S)
  rw [Finset.card_image_of_injective _ P_strictMono.injective] at h
  rw [rho_real _ (measurableSet_Bs.inter (measurable_Dz hS)), ← h]
  congr!

lemma Palm_real (μ : Measure (ℤ → Bool)) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (Palm μ).real S = (μ.real Bs)⁻¹ * μ.real (Bs ∩ Dz ⁻¹' S) := by
  rw [measureReal_def, Palm_apply μ hS, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl

/-- **The derivative of a row law is the previous row law.** -/
theorem Palm_rho (r : ℕ) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    (Palm (rho (r + 1))).real S = (rho r).real S := by
  have h1 := rho_Bs r MeasurableSet.univ
  simp only [preimage_univ, inter_univ, mem_univ, Finset.filter_true, card_row] at h1
  have := N_real_pos r
  have := N_real_pos (r + 1)
  rw [Palm_real _ hS, rho_Bs r hS, h1, rho_real r hS]
  field_simp

/-- **Lemma 1.2(a).** The derivative maps the row limits to row limits. -/
theorem palm_mem_LL {μ : Measure (ℤ → Bool)} (h : μ ∈ LL) : Palm μ ∈ LL := by
  have hM := LL_subset_MX h
  have := MX.prob hM
  have hP := MX.palm_mem hM
  have := MX.prob hP
  obtain ⟨U, hU, ht⟩ := LL_tables h
  obtain ⟨ν, hν⟩ := exists_lim (U.map (· - 1))
  have hU' : ((U.map (· - 1) : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
    (tendsto_sub_atTop_nat 1).mono_left hU
  have : (ν : Measure (ℤ → Bool)) = Palm μ := by
    refine TwoSided.ext_of_segCylinder fun a n w => ?_
    have hc := TwoSided.isClopen_segCylinder a w
    have hm := TwoSided.measurableSet_segCylinder a w
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    have h1 : Tendsto (fun r => (rho (r - 1)).real (TwoSided.segCylinder a w)) U
        (𝓝 ((ν : Measure (ℤ → Bool)).real (TwoSided.segCylinder a w))) := BD.tendsto_real hν hc
    have hB : μ.real Bs ≠ 0 := by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.mpr ⟨MX.Bs_pos hM, measure_ne_top _ _⟩
    have h2 := ((ht _ OM.isClopen_Bs).inv₀ hB).mul
      (ht _ (OM.isClopen_Bs.inter (hc.preimage OM.continuous_Dz)))
    rw [← Palm_real μ hm] at h2
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hU (eventually_ge_atTop 1)] with r hr
    obtain ⟨r, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← Palm_rho r hm, Palm_real _ hm]
  rw [← this]
  exact LL_iff.mpr ⟨_, hU', hν⟩

/-! ### Key tables of the rows -/

/-- Sites of row `r + n` whose `n`-key lies in `S`: the tiles are weighted by length. -/
theorem rho_kz (n r : ℕ) (S : Set (List Bool)) :
    (rho (r + n)).real {x | kz n x ∈ S} =
      (∑ a ∈ row r with keyK n a ∈ S, (Lty (keyK n a) : ℝ)) / N (r + n) := by
  rw [rho_real _ (measurableSet_kz n S)]
  congr 1
  have hdis : ((row (r + n)).filter fun s : ℕ => zsh s Kz ∈ {x | kz n x ∈ S}) =
      ((row r).filter fun a => keyK n a ∈ S).biUnion
        fun a => Finset.Ico (P^[n] a) (P^[n] (a + 1)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_biUnion, row, Finset.mem_Ico, Set.mem_ofPred_eq]
    have hm := P_iter_mono n
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨a, ha⟩ := exists_anc n s
      rw [(kz_Kz n ha).1] at h3
      refine ⟨a, ⟨⟨?_, ?_⟩, h3⟩, ha⟩
      · by_contra hc
        have := hm (show a + 1 ≤ u r by omega); rw [u_add] at this; omega
      · by_contra hc
        have := hm (show u (r + 1) ≤ a by omega)
        rw [u_add, show r + 1 + n = r + n + 1 by ring] at this; omega
    · rintro ⟨a, ⟨⟨h1, h2⟩, h3⟩, ha⟩
      rw [(kz_Kz n ha).1]
      have e1 := hm h1
      have e2 := hm (show a + 1 ≤ u (r + 1) by omega)
      rw [u_add] at e1 e2
      rw [show r + 1 + n = r + n + 1 by ring] at e2
      exact ⟨⟨by omega, by omega⟩, h3⟩
  rw [hdis, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.card_Ico, Lty_keyK]
  · intro a _ b _ hab
    have hm := P_iter_mono n
    rw [Function.onFun, Finset.disjoint_left]
    intro s h1 h2
    rw [Finset.mem_Ico] at h1 h2
    rcases lt_or_gt_of_ne hab with h | h
    · have := hm (show a + 1 ≤ b by omega); omega
    · have := hm (show b + 1 ≤ a by omega); omega

end FG
end Kol
