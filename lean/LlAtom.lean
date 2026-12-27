import LlRow
import DkLift
import KolakoskiCore.TileEmbed
import KolakoskiCore.OMThm

/-! limit-laws, Section 6: the atoms of the component law of an invariant law. -/
namespace Kol.Ll
open Set MeasureTheory Filter Topology ProbabilityTheory Kol.TT Kol.TZ Kol.FG
open Kol.FL (Law Gd)
open Kol.OM (cpl cpl_cpl)
open SymbolicDynamics
open scoped Classical ENNReal

variable {μ ξ η : Law}

/-- The sites of μ whose ergodic component is ξ. -/
def Wa (μ : Law) [IsFiniteMeasure μ] (ξ : Law) : Set (ℤ → Bool) := {x | cK μ x = ξ}

/-- The mass which the component law of μ gives to ξ. -/
noncomputable def at' (μ : Law) [IsFiniteMeasure μ] (ξ : Law) : ℝ≥0∞ := μ (Wa μ ξ)

lemma measurableSet_eq {X : Type*} [MeasurableSpace X] {κ ρ : Kernel X (ℤ → Bool)}
    [IsMarkovKernel κ] : MeasurableSet {x | κ x = ρ x} := by
  have e : {x | κ x = ρ x} = ⋂ a : ℤ, ⋂ n : ℕ, ⋂ w : Fin n → Bool,
      {x | κ x (TwoSided.segCylinder a w) = ρ x (TwoSided.segCylinder a w)} := by
    ext x
    simp only [mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h a n w => by rw [h],fun h => TwoSided.ext_of_segCylinder h⟩
  rw [e]
  exact .iInter fun a => .iInter fun n => .iInter fun w =>
    measurableSet_eq_fun (κ.measurable_coe (TwoSided.measurableSet_segCylinder a w))
      (ρ.measurable_coe (TwoSided.measurableSet_segCylinder a w))

variable [IsFiniteMeasure μ]

lemma measurableSet_Wa (ξ : Law) : MeasurableSet (Wa μ ξ) :=
  measurableSet_eq (κ := cK μ) (ρ := Kernel.const _ ξ)

/-- The kernel is almost surely constant on each component. -/
lemma cK_idem (hμ : μ ∈ MX) : ∀ᵐ a ∂μ, ∀ᵐ x ∂cK μ a, cK μ x = cK μ a :=
  hμ.2.1.ae_condExpKernel_eq_of_ergodic bind_cK (cK_ergodic hμ)

/-- μ restricted to the sites of the component ξ is a multiple of ξ. -/
lemma atom_restrict (hμ : μ ∈ MX) {S : Set (ℤ → Bool)} (hS : MeasurableSet S) :
    μ (S ∩ Wa μ ξ) = at' μ ξ * ξ S := by
  have hW := measurableSet_Wa (μ := μ) ξ
  have e : μ (S ∩ Wa μ ξ) = ∫⁻ a, cK μ a (S ∩ Wa μ ξ) ∂μ := by
    have := congrArg (fun m : Law => m (S ∩ Wa μ ξ)) (bind_cK (μ := μ))
    rw [← this]
    exact Measure.bind_apply (hS.inter hW) (cK μ).aemeasurable
  have f : ∫⁻ a, cK μ a (S ∩ Wa μ ξ) ∂μ = ∫⁻ a, (Wa μ ξ).indicator (fun _ => ξ S) a ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [cK_idem hμ] with a ha
    by_cases h : a ∈ Wa μ ξ
    · rw [indicator_of_mem h]
      have h' : cK μ a = ξ := h
      have : (S ∩ Wa μ ξ : Set (ℤ → Bool)) =ᵐ[cK μ a] S := by
        filter_upwards [ha] with x hx
        change (x ∈ S ∧ cK μ x = ξ) ↔ x ∈ S
        rw [hx]; exact and_iff_left h'
      rw [measure_congr this,h']
    · rw [indicator_of_notMem h]
      have : ∀ᵐ x ∂cK μ a, x ∉ S ∩ Wa μ ξ := by
        filter_upwards [ha] with x hx g
        exact h (hx.symm.trans g.2)
      exact measure_eq_zero_iff_ae_notMem.2 this
  rw [e,f,lintegral_indicator_const hW,mul_comm]; rfl

lemma atom_ac (hμ : μ ∈ MX) (h : at' μ ξ ≠ 0) : ξ ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun S hS z => ?_
  have := atom_restrict (ξ := ξ) hμ hS
  rw [measure_mono_null inter_subset_left z] at this
  exact (mul_eq_zero.1 this.symm).resolve_left h

/-- A law with positive mass in the component law is ergodic. -/
lemma atom_good (hμ : μ ∈ MX) (h : at' μ ξ ≠ 0) : Gd ξ := by
  obtain ⟨x,hx,a,b⟩ := ((frequently_ae_mem_iff.2 h).and_eventually
    ((cK_mem hμ).and (cK_ergodic hμ))).exists
  have e : cK μ x = ξ := hx
  exact ⟨e ▸ a,e ▸ b⟩

/-- An ergodic law which is absolutely continuous with respect to μ lives on its own component. -/
lemma atom_full (hμ : μ ∈ MX) (g : Gd ξ) (a : ξ ≪ μ) : ∀ᵐ x ∂ξ, cK μ x = ξ := by
  have := MX.prob g.1
  have key (S : Set (ℤ → Bool)) (hS : MeasurableSet S) : ∀ᵐ x ∂ξ, cK μ x S = ξ S := by
    let f : (ℤ → Bool) → ℝ := S.indicator fun _ => 1
    have mf : Measurable f := measurable_const.indicator hS
    have fi (ρ : Law) (_ : IsFiniteMeasure ρ) : Integrable f ρ := (integrable_const 1).indicator hS
    have fv (ρ : Law) : ∫ x, f x ∂ρ = ρ.real S := integral_indicator_one hS
    have b : ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ (zsh 1) f n x) atTop
        (𝓝 ((cK μ x).real S)) := by
      have h : ∀ᵐ x ∂μ.bind (cK μ), Tendsto (fun n => birkhoffAverage ℝ (zsh 1) f n x) atTop
          (𝓝 ((cK μ x).real S)) := by
        refine Measure.ae_comp_of_ae_ae (measurableSet_tendsto_fun
          (fun n => measurable_birkhoffAverage (measurable_zsh 1) mf n)
          ((cK μ).measurable_coe hS).ennreal_toReal) ?_
        filter_upwards [cK_idem hμ,cK_ergodic hμ] with y h1 h2
        have h3 := h2.ae_tendsto_birkhoffAverage (fi (cK μ y) inferInstance)
        filter_upwards [h1,h3] with x h4 h5
        rw [h4,← fv]; exact h5
      rwa [bind_cK] at h
    filter_upwards [a.ae_le b,g.2.ae_tendsto_birkhoffAverage (fi ξ inferInstance)] with x h1 h2
    rw [fv] at h2
    exact (measureReal_eq_measureReal_iff).1 (tendsto_nhds_unique h1 h2)
  have all : ∀ᵐ x ∂ξ, ∀ (a : ℤ) (n : ℕ) (w : Fin n → Bool),
      cK μ x (TwoSided.segCylinder a w) = ξ (TwoSided.segCylinder a w) :=
    ae_all_iff.2 fun a => ae_all_iff.2 fun n => ae_all_iff.2 fun w =>
      key _ (TwoSided.measurableSet_segCylinder a w)
  exact all.mono fun x h => TwoSided.ext_of_segCylinder h

/-- Only countably many components have positive mass. -/
lemma atoms_countable : {ξ | at' μ ξ ≠ 0}.Countable := by
  have := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := Wa μ)
    (fun ξ => measurableSet_Wa ξ) fun ξ ζ ne => by
      refine Set.disjoint_left.2 fun x h1 h2 => ne ?_
      exact (show cK μ x = ξ from h1).symm.trans h2
  exact this.mono fun ξ h => pos_iff_ne_zero.2 h

/-- An average over sites of a function of the component which vanishes off a countable set. -/
lemma integral_atoms {h : Law → ℝ≥0∞} {N : Set Law} (hN : N.Countable) (h0 : ∀ ξ ∉ N, h ξ = 0) :
    ∫⁻ x, h (cK μ x) ∂μ = ∑' ξ, at' μ ξ * h ξ := by
  have := hN.to_subtype
  have e (x : ℤ → Bool) : h (cK μ x) = ∑' ξ : N, (Wa μ ξ.1).indicator (fun _ => h ξ.1) x := by
    by_cases m : cK μ x ∈ N
    · rw [tsum_eq_single ⟨_,m⟩ fun ξ ne => indicator_of_notMem (fun g => ne (Subtype.ext
        (show cK μ x = ξ.1 from g).symm)) _]
      rw [indicator_of_mem (show x ∈ Wa μ (cK μ x) from rfl)]
    · rw [h0 _ m]
      refine (tsum_eq_zero_iff.2 fun ξ => indicator_of_notMem (fun g => m ?_) _).symm
      rw [show cK μ x = ξ.1 from g]; exact ξ.2
  simp_rw [e]
  refine (lintegral_tsum (f := fun (ξ : N) x => (Wa μ ξ.1).indicator (fun _ => h ξ.1) x)
    fun ξ => (measurable_const.indicator (measurableSet_Wa ξ.1)).aemeasurable).trans ?_
  have f (ξ : N) : ∫⁻ x, (Wa μ ξ.1).indicator (fun _ => h ξ.1) x ∂μ = at' μ ξ.1 * h ξ.1 := by
    rw [lintegral_indicator_const (measurableSet_Wa ξ.1),mul_comm]; rfl
  simp_rw [f]
  refine tsum_subtype_eq_of_support_subset (f := fun ξ => at' μ ξ * h ξ) fun ξ g => ?_
  by_contra n
  exact g (by change at' μ ξ * h ξ = 0; rw [h0 ξ n,mul_zero])

/-- Two independent sites have the same component: the probability is Σ α{ξ}². -/
theorem pair_same : (μ.prod μ) {p | cK μ p.1 = cK μ p.2} = ∑' ξ, at' μ ξ * at' μ ξ := by
  have m : MeasurableSet {p : (ℤ → Bool) × (ℤ → Bool) | cK μ p.1 = cK μ p.2} :=
    measurableSet_eq (κ := (cK μ).comap _ measurable_fst) (ρ := (cK μ).comap _ measurable_snd)
  rw [Measure.prod_apply m,← integral_atoms (atoms_countable (μ := μ)) fun ξ h => not_not.1 h]
  refine lintegral_congr fun x => congrArg μ (Set.ext fun y => ?_)
  exact eq_comm

lemma cplcpl (ξ : Law) : (ξ.map cpl).map cpl = ξ := by
  rw [Measure.map_map measurable_cpl' measurable_cpl']
  have : cpl ∘ cpl = id := funext cpl_cpl
  rw [this,Measure.map_id]

/-- The component of the second site is the image of the first under the exchange. -/
theorem pair_flip : (μ.prod μ) {p | cK μ p.2 = (cK μ p.1).map cpl} =
    ∑' ξ, at' μ ξ * at' μ (ξ.map cpl) := by
  have m : MeasurableSet {p : (ℤ → Bool) × (ℤ → Bool) | cK μ p.2 = (cK μ p.1).map cpl} := by
    have := measurableSet_eq (κ := (cK μ).comap _ (measurable_snd (α := ℤ → Bool)))
      (ρ := ((cK μ).map cpl).comap _ (measurable_fst (β := ℤ → Bool)))
    simpa only [Kernel.comap_apply,Kernel.map_apply _ measurable_cpl'] using this
  rw [Measure.prod_apply m,← integral_atoms (μ := μ) (h := fun ξ => at' μ (ξ.map cpl))
    (N := (fun ξ : Law => ξ.map cpl) '' {ξ | at' μ ξ ≠ 0}) (atoms_countable.image _) fun ξ h => ?_]
  · rfl
  · by_contra n
    exact h ⟨_,n,cplcpl ξ⟩

end Kol.Ll
#print axioms Kol.Ll.atom_full
#print axioms Kol.Ll.pair_same
#print axioms Kol.Ll.pair_flip
