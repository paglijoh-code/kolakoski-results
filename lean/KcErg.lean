import KcRev

/-! `results/measures/keane-criteria`, Section 2.2: the maps preserve null sets of components,
Theorem 5 (reversible components) and Theorem 6 (the zero–one law). -/
namespace Kol.Kc
open Kol.TT Kol.TZ Kol.FG Kol.DZ.Ray Kol.Aer Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.FL (Gd nuP Kp kp_good kp_iter measurable_Kp)
open Kol.OM (cpl Dz_cpl cpl_cpl exists_rs_eq)
open scoped ENNReal
variable {x y z : ℤ → Bool} {μ ξ η m : Measure (ℤ → Bool)} {Φ Ψ : (ℤ → Bool) → ℤ → Bool}

/-- The tower before normalisation. -/
noncomputable def Ua (Φ : (ℤ → Bool) → ℤ → Bool) (ξ : Measure (ℤ → Bool)) : Measure (ℤ → Bool) :=
  Tw ((ξ.restrict B2).map Φ)

lemma Ua_apply (hΦ : Good Φ) (ξ : Measure (ℤ → Bool)) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    Ua Φ ξ E = ∑ j ∈ Finset.range 4, ξ (B2 ∩ Φ ⁻¹' ({z | j < tm z} ∩ zsh (j : ℤ) ⁻¹' E)) := by
  rw [Ua, Tw_apply hE]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (meas_lt j).inter (measurable_zsh (j : ℤ) hE)
  rw [Measure.map_apply hΦ.meas h, Measure.restrict_apply' meas_B2, inter_comm]

lemma La_Ua (hΦ : Good Φ) (hξ : ξ ∈ MX) :
    Ua Φ ξ univ ≠ 0 ∧ Ua Φ ξ univ ≠ ∞ ∧ La Φ ξ = (Ua Φ ξ univ)⁻¹ • Ua Φ ξ := by
  have := MX.prob hξ
  obtain ⟨a, b⟩ := mass hΦ hξ
  have c0 : (ξ B2)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have c1 : (ξ B2)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (B2_pos hξ)
  have e : Tw ((rb ξ).map Φ) = (ξ B2)⁻¹ • Ua Φ ξ := by
    rw [rb, Measure.map_smul, Tw_smul]
    · rfl
    · exact hΦ.meas.aemeasurable
  rw [e, smul_apply, smul_eq_mul] at a b
  refine ⟨fun h => a (by rw [h, mul_zero]), fun h => b (by rw [h, ENNReal.mul_top c0]), ?_⟩
  rw [La, e, smul_apply, smul_eq_mul, smul_smul, ENNReal.mul_inv (.inl c0) (.inl c1), mul_right_comm,
    ENNReal.inv_mul_cancel c0 c1, one_mul]

lemma meas_Ua (hΦ : Good Φ) {E : Set (ℤ → Bool)} (hE : MeasurableSet E) :
    Measurable fun ω => Ua Φ (Kp ω) E := by
  simp only [Ua_apply hΦ _ hE]
  exact Finset.measurable_fun_sum _ fun j _ => (Measure.measurable_coe (meas_B2.inter
    (hΦ.meas ((meas_lt j).inter (measurable_zsh (j : ℤ) hE))))).comp measurable_Kp

lemma lint_Kp {E : Set (ℤ → Bool)} (hE : MeasurableSet E) : ∫⁻ ω, Kp ω E ∂nu = nu E := by
  conv_rhs => rw [← bind_cK (μ := nu), Measure.bind_apply hE (cK nu).aemeasurable]
  rfl

/-- **Lemma 4, null sets.** A property of almost every component holds for almost every image of
one. -/
theorem kp_La (hΦ : Good Φ) {p : Measure (ℤ → Bool) → Prop} (h : ∀ᵐ ω ∂nu, p (Kp ω)) :
    ∀ᵐ ω ∂nu, p (La Φ (Kp ω)) := by
  classical
  have mU := meas_Ua hΦ (E := univ) .univ
  let κ0 : Kernel (ℤ → Bool) (ℤ → Bool) := ⟨fun ω => (Ua Φ (Kp ω) univ)⁻¹ • Ua Φ (Kp ω),
    Measure.measurable_of_measurable_coe _ fun S hS => by
      simp only [smul_apply, smul_eq_mul]; exact mU.inv.mul (meas_Ua hΦ hS)⟩
  have hs : MeasurableSet {ω | Ua Φ (Kp ω) univ ≠ 0 ∧ Ua Φ (Kp ω) univ ≠ ∞} :=
    (mU (measurableSet_singleton 0)).compl.inter (mU (measurableSet_singleton ∞)).compl
  let κ : Kernel (ℤ → Bool) (ℤ → Bool) :=
    Kernel.piecewise hs κ0 (Kernel.const _ (Measure.dirac fun _ => true))
  have e1 ω (hω : Ua Φ (Kp ω) univ ≠ 0 ∧ Ua Φ (Kp ω) univ ≠ ∞) :
      κ ω = (Ua Φ (Kp ω) univ)⁻¹ • Ua Φ (Kp ω) := by
    simp only [κ, Kernel.piecewise_apply]; exact ite_eq_left hω
  have hM : IsMarkovKernel κ := ⟨fun ω => by
    by_cases hω : Ua Φ (Kp ω) univ ≠ 0 ∧ Ua Φ (Kp ω) univ ≠ ∞
    · rw [e1 ω hω]
      exact ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hω.1 hω.2]⟩
    · have : κ ω = Measure.dirac fun _ => true := by
        simp only [κ, Kernel.piecewise_apply]; exact ite_eq_right hω
      rw [this]; infer_instance⟩
  have e2 : ∀ᵐ ω ∂nu, κ ω = La Φ (Kp ω) := by
    filter_upwards [kp_good] with ω g
    obtain ⟨a, b, c⟩ := La_Ua hΦ g.1
    rw [e1 ω ⟨a, b⟩, c]
  have hb : (nu.withDensity fun ω => Ua Φ (Kp ω) univ).bind κ = nu := by
    refine Measure.ext fun E hE => ?_
    rw [Measure.bind_apply hE κ.aemeasurable, lintegral_withDensity_eq_lintegral_mul _ mU
      (κ.measurable_coe hE)]
    have a : ∫⁻ ω, ((fun ω => Ua Φ (Kp ω) univ) * fun ω => κ ω E) ω ∂nu =
        ∫⁻ ω, Ua Φ (Kp ω) E ∂nu := by
      refine lintegral_congr_ae ?_
      filter_upwards [kp_good] with ω g
      obtain ⟨a, b, -⟩ := La_Ua hΦ g.1
      rw [Pi.mul_apply, e1 ω ⟨a, b⟩, smul_apply, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel a b, one_mul]
    rw [a]
    simp only [Ua_apply hΦ _ hE]
    have mj (j : ℕ) := (meas_lt j).inter (measurable_zsh (j : ℤ) hE)
    have s := lintegral_finsetSum (μ := nu) (Finset.range 4)
      (f := fun j ω => Kp ω (B2 ∩ Φ ⁻¹' ({z | j < tm z} ∩ zsh (j : ℤ) ⁻¹' E))) fun j _ =>
        (Measure.measurable_coe (meas_B2.inter (hΦ.meas (mj j)))).comp measurable_Kp
    rw [s]
    have b : ∑ j ∈ Finset.range 4, ∫⁻ ω, Kp ω (B2 ∩ Φ ⁻¹' ({z | j < tm z} ∩ zsh (j : ℤ) ⁻¹' E)) ∂nu =
        ∑ j ∈ Finset.range 4, nu (B2 ∩ ({z | j < tm z} ∩ zsh (j : ℤ) ⁻¹' E)) :=
      Finset.sum_congr rfl fun j _ => by
        rw [lint_Kp (meas_B2.inter (hΦ.meas (mj j))), hΦ.law _ (mj j)]
    rw [b]
    conv_rhs => rw [← Tw_restrict nu_mem, Tw_apply hE]
    exact Finset.sum_congr rfl fun j _ => by rw [Measure.restrict_apply' meas_B2, inter_comm]
  have he : ∀ᵐ ω ∂nu, Ergodic (zsh 1) (κ ω) := by
    filter_upwards [e2, kp_good] with ω a b
    rw [a]; exact La_ergodic hΦ b
  have r := nu_mem.2.1.ae_of_ae_condExpKernel hb
    ((withDensity_absolutelyContinuous _ _).ae_le he) h
  rw [ae_withDensity_iff mU] at r
  filter_upwards [r, e2, kp_good] with ω a b g
  have := a (La_Ua hΦ g.1).1
  rwa [b] at this

/-! ### Theorem 5 -/

lemma kp_of_erg (h : Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, Kp ω = nu := cmp_of_ergodic nu_mem h

/-- (ii) ⟹ (i). -/
theorem erg_of_sym (h : ∀ᵐ ω ∂nu, (Kp ω).map cpl = Kp ω) : Ergodic (zsh 1) nu := by
  have a : ∀ᵐ ω ∂nu, ∀ j, (Palm^[j] (Kp ω)).map cpl = Palm^[j] (Kp ω) :=
    ae_all_iff.2 fun j => kp_iter (p := fun η => η.map cpl = η) h j
  obtain ⟨ω, b, g⟩ := (a.and kp_good).exists
  exact (lemma1_5 g.1 g.2 b).2

/-- (iii) ⟹ (ii). -/
theorem sym_of_rev_ae (h : ∀ᵐ ω ∂nu, (Kp ω).map rf = Kp ω) : ∀ᵐ ω ∂nu, (Kp ω).map cpl = Kp ω := by
  filter_upwards [h, kp_La good_Iv (p := fun η => η.map rf = η) h, kp_good] with ω a b g
  exact sym_of_rev g.1 a b

/-- **Theorem 5 (reversible components).** -/
theorem theorem5 : List.TFAE [Ergodic (zsh 1) nu, ∀ᵐ ω ∂nu, (Kp ω).map cpl = Kp ω,
    ∀ᵐ ω ∂nu, (Kp ω).map rf = Kp ω] := by
  tfae_have 1 → 3 := fun h => by
    filter_upwards [kp_of_erg h] with ω a; rw [a, nu_rf]
  tfae_have 3 → 2 := sym_of_rev_ae
  tfae_have 2 → 1 := erg_of_sym
  tfae_finish

/-! ### Theorem 6 -/

/-- The point is typical for its component, and its derivative for the derived component. -/
theorem kp_DD {A : Set (Measure (ℤ → Bool))} (hA : MeasurableSet A)
    (h : ∀ ξ, Gd ξ → ξ ∈ A → Palm ξ ∈ A) : ∀ᵐ x ∂nu, Kp x ∈ A → Kp (DD x) ∈ A := by
  have key (m : Measure (ℤ → Bool)) (hm : IsFiniteMeasure m) (e : m = nu) :
      ∀ᵐ ω ∂nu, ∀ᵐ y ∂Palm (Kp ω), cmp m y = Palm (Kp ω) := by
    obtain ⟨h1, κ', hk, h2, h3, h4⟩ := palm_decomp nu_mem bind_cK (cK_ergodic nu_mem)
    have hd : Measurable fun ω => cK nu ω Bs / nu Bs :=
      ((cK nu).measurable_coe measurableSet_Bs).div_const _
    have h4 := h4.trans (Palm_nu.trans e.symm)
    have hi : MeasurePreserving (zsh 1) m m := by rw [e]; exact nu_mem.2.1
    have h5 := hi.ae_condExpKernel_eq_of_ergodic h4
      ((withDensity_absolutelyContinuous _ _).ae_le h3)
    rw [ae_withDensity_iff hd] at h5
    filter_upwards [h5, h1, h2] with ω a b c
    have := a b.2; rw [c] at this; exact this
  have k := key nu inferInstance rfl
  have own := nu_mem.2.1.ae_condExpKernel_eq_of_ergodic bind_cK (cK_ergodic nu_mem)
  have mA : MeasurableSet {x | Kp x ∈ A → Kp (DD x) ∈ A} := by
    have : {x | Kp x ∈ A → Kp (DD x) ∈ A} = (Kp ⁻¹' A)ᶜ ∪ (Kp ∘ DD) ⁻¹' A := by
      ext x; simp only [Set.mem_ofPred_eq, mem_union, mem_compl_iff, Set.mem_preimage]
      exact imp_iff_not_or
    rw [this]
    exact (measurable_Kp hA).compl.union ((measurable_Kp.comp measurable_DD) hA)
  change nu {x | Kp x ∈ A → Kp (DD x) ∈ A}ᶜ = 0
  have mK : Measurable fun ω => Kp ω {x | Kp x ∈ A → Kp (DD x) ∈ A}ᶜ :=
    (Measure.measurable_coe mA.compl).comp measurable_Kp
  rw [← lint_Kp mA.compl, lintegral_eq_zero_iff mK]
  filter_upwards [k, own, kp_good] with ω a b g
  have b' : ∀ᵐ x ∂Kp ω, Kp x = Kp ω := b
  have a' : ∀ᵐ x ∂Kp ω, Kp (DD x) = Palm (Kp ω) := by
    set N := toMeasurable (Palm (Kp ω)) {y | ¬ Kp y = Palm (Kp ω)}
    have hN : Palm (Kp ω) N = 0 := by rw [measure_toMeasurable]; exact a
    have mN : MeasurableSet N := measurableSet_toMeasurable _ _
    have := MX.prob g.1
    rw [Palm_apply _ mN, mul_eq_zero] at hN
    have n0 := hN.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    have n1 := (mp_zsh g.1 (-1)).measure_preimage
      (measurableSet_Bs.inter (measurable_Dz mN)).nullMeasurableSet
    rw [n0] at n1
    filter_upwards [ae_Xs g.1, measure_eq_zero_iff_ae_notMem.1 n0, measure_eq_zero_iff_ae_notMem.1 n1]
      with x hx c1 c2
    have hN' := noTri_of_mem_Xs hx
    by_contra bad
    have w : DD x ∈ N := subset_toMeasurable _ _ bad
    have h0 := isRS_hd hN'
    rcases st_cases x with ⟨c, -⟩ | ⟨c, -⟩
    · exact c2 (by rw [hd, c] at h0; rw [DD, hd, c] at w; exact ⟨h0, w⟩)
    · exact c1 (by rw [hd, c, zsh_zero] at h0; rw [DD, hd, c, zsh_zero] at w; exact ⟨h0, w⟩)
  change Kp ω {x | Kp x ∈ A → Kp (DD x) ∈ A}ᶜ = 0
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [a', b'] with x c d
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_not]
  rw [c, d]; exact h _ g

/-- **Theorem 6 (zero–one law).** A Borel set of ergodic laws which the derivative maps into itself
has mass 0 or 1. -/
theorem theorem6 {A : Set (Measure (ℤ → Bool))} (hA : MeasurableSet A)
    (h : ∀ ξ, Gd ξ → ξ ∈ A → Palm ξ ∈ A) :
    (∀ᵐ ω ∂nu, Kp ω ∉ A) ∨ ∀ᵐ ω ∂nu, Kp ω ∈ A := by
  have mp : MeasurableSet {x | Kp x ∈ A} := measurable_Kp hA
  have mA : MeasurableSet {x | Kp x ∈ A → Kp (DD x) ∈ A} := by
    have : {x | Kp x ∈ A → Kp (DD x) ∈ A} = (Kp ⁻¹' A)ᶜ ∪ (Kp ∘ DD) ⁻¹' A := by
      ext x; simp only [Set.mem_ofPred_eq, mem_union, mem_compl_iff, Set.mem_preimage]
      exact imp_iff_not_or
    rw [this]
    exact mp.compl.union ((measurable_Kp.comp measurable_DD) hA)
  have k := (Dk.np_ae mA).2 (kp_DD hA h)
  rcases Dk.np_ergodic.ae_empty_or_univ_of_ae_le_preimage mp.nullMeasurableSet k with e | e
  · left
    refine (Dk.np_ae mp.compl).1 ?_
    filter_upwards [e] with x hx hpx
    exact (hx.mp hpx : x ∈ (∅ : Set _))
  · right
    refine (Dk.np_ae mp).1 ?_
    filter_upwards [e] with x hx
    exact hx.mpr trivial

end Kol.Kc
