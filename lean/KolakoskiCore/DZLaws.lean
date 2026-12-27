import KolakoskiCore.DZIid
import KolakoskiCore.FGNote
import Foundations.Dynamics.Ergodic.NaturalExtension
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# dekking-zero-one §10.8: the space of invariant laws

* `LX`: the compact metrizable space of shift-invariant probabilities on `X`, with the Palm map `TL`
  and the mean `mL`, both continuous.
* `comp_law`: the law `α` of the ergodic component of a Palm-fixed law of mean `λ`, with
  `∫ f(Δ̂ξ) λ/b(Δ̂ξ) dα = ∫ f dα`.
* `low_end`: for a Palm-fixed law of mean `λ` there is a two-sided ergodic chain with summable weights
  at `t = λ`, or an ergodic law which returns to itself with weights tending to `1`.
-/

namespace Kol
namespace DZ
namespace Ray

open List TT TZ OM Set FG MeasureTheory Filter Topology ProbabilityTheory
open MeasureTheory.NaturalExtension
open scoped ENNReal

/-- The space of shift-invariant probabilities on `X`. -/
def LX : Type := {μ : ProbabilityMeasure (ℤ → Bool) // (μ : Measure (ℤ → Bool)) ∈ MX}

/-- The underlying measure. -/
def LX.m (x : LX) : Measure (ℤ → Bool) := (x.1 : Measure (ℤ → Bool))

lemma LX.mem (x : LX) : x.m ∈ MX := x.2

instance (x : LX) : IsProbabilityMeasure x.m := MX.prob x.mem

/-- A law as a point. -/
def mkL {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) : LX := ⟨⟨μ, MX.prob h⟩, h⟩

@[simp] lemma mkL_m {μ : Measure (ℤ → Bool)} (h : μ ∈ MX) : (mkL h).m = μ := rfl

lemma LX.ext {x y : LX} (h : x.m = y.m) : x = y := Subtype.ext (Subtype.ext h)

instance : TopologicalSpace LX := inferInstanceAs (TopologicalSpace
  {μ : ProbabilityMeasure (ℤ → Bool) // (μ : Measure (ℤ → Bool)) ∈ MX})
instance : MeasurableSpace LX := borel LX
instance : BorelSpace LX := ⟨rfl⟩
instance : TopologicalSpace.MetrizableSpace LX :=
  (IsEmbedding.subtypeVal (p := fun μ : ProbabilityMeasure (ℤ → Bool) =>
    (μ : Measure (ℤ → Bool)) ∈ MX)).metrizableSpace

instance : CompactSpace LX := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact
    (?_ : IsClosed {μ : ProbabilityMeasure (ℤ → Bool) | (μ : Measure (ℤ → Bool)) ∈ MX}))
  refine isClosed_of_closure_subset fun l hl => ?_
  have := mem_closure_iff_comap_neBot.1 hl
  exact MX_of_tendsto (m := fun x : {μ : ProbabilityMeasure (ℤ → Bool) //
      (μ : Measure (ℤ → Bool)) ∈ MX} => x.1) (l := l) tendsto_comap fun x => x.2

/-- The Palm map. -/
noncomputable def TL (x : LX) : LX := mkL (MX.palm_mem x.mem)

@[simp] lemma TL_m (x : LX) : (TL x).m = Palm x.m := rfl

lemma continuous_TL : Continuous TL := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h0 : Tendsto (fun y : LX => y.1) (𝓝 x) (𝓝 x.1) := continuous_subtype_val.tendsto x
  obtain ⟨l', m', e1, e2, h⟩ := tendsto_palm h0 fun y => y.2
  refine tendsto_subtype_rng.2 ?_
  have a1 : l' = (TL x).1 := Subtype.ext e1
  have a2 : m' = fun y => (TL y).1 := funext fun y => Subtype.ext (e2 y)
  rw [a1, a2] at h; exact h

lemma continuous_real {S : Set (ℤ → Bool)} (hS : IsClopen S) : Continuous fun x : LX => x.m.real S :=
  continuous_iff_continuousAt.2 fun x =>
    BD.tendsto_real (μs := fun y : LX => y.1) (continuous_subtype_val.tendsto x) hS

/-- The mean. -/
noncomputable def mL (x : LX) : ℝ := mb x.m

lemma continuous_mL : Continuous mL :=
  continuous_const.add (continuous_real ((isClopen_discrete {true}).preimage (continuous_apply 0)))

lemma mL_pos (x : LX) : 0 < mL x := by have := (mb_bounds x.mem).1; rw [mL]; linarith

/-- The index set of cylinders. -/
abbrev CylI := Σ p : ℤ × ℕ, (Fin p.2 → Bool)

/-- The cylinder coordinates. -/
noncomputable def eL (x : LX) (i : CylI) : ℝ := x.m.real (SymbolicDynamics.TwoSided.segCylinder i.1.1 i.2)

lemma emb_eL : MeasurableEmbedding eL := by
  refine (Continuous.isClosedEmbedding (continuous_pi fun i => continuous_real
    (SymbolicDynamics.TwoSided.isClopen_segCylinder _ _)) fun x y h => LX.ext ?_).measurableEmbedding
  refine SymbolicDynamics.TwoSided.ext_of_segCylinder fun a n w => ?_
  exact (measureReal_eq_measureReal_iff).1 (congrFun h ⟨(a, n), w⟩)

variable {μ : Measure (ℤ → Bool)}

/-- The weight in the nonsingularity relation. -/
noncomputable def rL (l : ℝ) (x : LX) : ℝ := l / mL (TL x)

lemma rL_pos {l : ℝ} (hl : 0 < l) (x : LX) : 0 < rL l x := div_pos hl (mL_pos _)

lemma continuous_rL (l : ℝ) : Continuous (rL l) :=
  continuous_const.div (continuous_mL.comp continuous_TL) fun x => (mL_pos _).ne'

/-- The component map. -/
theorem exists_comp (hμ : μ ∈ MX) [IsFiniteMeasure μ] : ∃ c : (ℤ → Bool) → LX, Measurable c ∧
    (∀ᵐ ω ∂μ, (c ω).m = cK μ ω) := by
  classical
  obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 (cK_mem hμ))
  have hg : ∀ ω ∉ t, cK μ ω ∈ MX := fun ω h => by_contra fun hc => h (h1 hc)
  let c : (ℤ → Bool) → LX := fun ω => if h : ω ∈ t then mkL hμ else mkL (hg ω h)
  refine ⟨c, emb_eL.measurable_comp_iff.1 (measurable_pi_iff.2 fun i => ?_), ?_⟩
  · have hm := SymbolicDynamics.TwoSided.measurableSet_segCylinder i.1.1 i.2
    have : (fun ω => (eL ∘ c) ω i) = fun ω => if ω ∈ t then
        μ.real (SymbolicDynamics.TwoSided.segCylinder i.1.1 i.2) else
        (cK μ ω).real (SymbolicDynamics.TwoSided.segCylinder i.1.1 i.2) := by
      funext ω
      simp only [Function.comp_apply, eL, c]
      split_ifs <;> rfl
    rw [this]
    exact Measurable.ite h2 measurable_const ((cK μ).measurable_coe hm).ennreal_toReal
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h3] with ω hω
    simp only [c, dite_eq_right hω, mkL_m]

/-- **The law of the components.** -/
theorem comp_law (hμ : μ ∈ MX) (hf : Palm μ = μ) : ∃ α : Measure LX, IsProbabilityMeasure α ∧
    (∀ᵐ x ∂α, Ergodic (zsh 1) x.m) ∧
    (∀ f : LX → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (TL x) * ENNReal.ofReal (rL (mb μ) x) ∂α = ∫⁻ x, f x ∂α) ∧
    ∀ S, MeasurableSet S → ∫⁻ x, x.m S ∂α = μ S := by
  have := MX.prob hμ
  obtain ⟨c, hc, hcm⟩ := exists_comp hμ
  have herg := cK_ergodic hμ
  have hmS : ∀ S, MeasurableSet S → Measurable fun x : LX => x.m S := fun S hS => by
    refine MeasurableSpace.induction_on_inter (C := fun S _ => Measurable fun x : LX => x.m S)
      SymbolicDynamics.TwoSided.pi_eq_generateFrom_windowSets
      SymbolicDynamics.TwoSided.isPiSystem_windowSets ?_ ?_ ?_ ?_ S hS
    · simp
    · rintro _ ⟨n, T, rfl⟩
      have h1 : IsClopen (SymbolicDynamics.TwoSided.seg (-(n : ℤ)) (2 * n) ⁻¹' T :
          Set (ℤ → Bool)) := (isClopen_discrete T).preimage
            (continuous_pi fun i => continuous_apply _)
      have h2 := (continuous_real h1).measurable.ennreal_ofReal
      simpa [ofReal_measureReal] using h2
    · intro t ht ih
      simp only [prob_compl_eq_one_sub ht]
      exact measurable_const.sub ih
    · intro g hd hg ih
      simp only [measure_iUnion hd hg]
      exact Measurable.tsum ih
  refine ⟨μ.map c, (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance,
    ?_, fun f hf' => ?_, fun S hS => ?_⟩
  · obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 (hcm.and herg))
    let K : Kernel LX (ℤ → Bool) := ⟨fun x => x.m, Measure.measurable_of_measurable_coe _ hmS⟩
    have hK : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure x.m)⟩
    have hW : MeasurableSet {q : LX × (ℤ → Bool) | q.2 ∉ t ∧ c q.2 = q.1} :=
      (measurable_snd h2.compl).inter (measurableSet_eq_fun (hc.comp measurable_snd) measurable_fst)
    have hq : MeasurableSet {x : LX | x.m {y | y ∉ t ∧ c y = x} = 1} :=
      (Kernel.measurable_kernel_prodMk_left (κ := K) hW) (measurableSet_singleton 1)
    have h4 : ∀ᵐ x ∂μ.map c, x.m {y | y ∉ t ∧ c y = x} = 1 := by
      rw [ae_map_iff hc.aemeasurable hq]
      have h5 := hμ.2.1.ae_condExpKernel_eq_of_ergodic bind_cK herg
      have h6 : ∀ᵐ a ∂μ, ∀ᵐ x ∂cK μ a, x ∉ t := by
        refine Measure.ae_ae_of_ae_comp (κ := cK μ) (?_ : ∀ᵐ x ∂(μ.bind (cK μ)), _)
        rw [bind_cK]; exact measure_eq_zero_iff_ae_notMem.1 h3
      filter_upwards [h5, h6, hcm] with ω a1 a2 a3
      refine (prob_compl_eq_zero_iff ((h2.compl).inter (hc (measurableSet_singleton (c ω))))).1 ?_
      rw [a3]
      change ∀ᵐ y ∂cK μ ω, y ∉ t ∧ c y = c ω
      filter_upwards [a1, a2] with y b1 b2
      refine ⟨b2, LX.ext ?_⟩
      have b3 := not_not.1 fun h => b2 (h1 h)
      rw [b3.1, a3]; exact b1
    filter_upwards [h4] with x hx
    have hne : {y | y ∉ t ∧ c y = x}.Nonempty := by
      by_contra hc'
      rw [Set.not_nonempty_iff_eq_empty.1 hc', measure_empty] at hx
      exact zero_ne_one hx
    obtain ⟨y, hy, rfl⟩ := hne
    have b3 := not_not.1 fun h => hy (h1 h)
    rw [b3.1]; exact b3.2
  · rw [lintegral_map (f := fun x => f (TL x) * ENNReal.ofReal (rL (mb μ) x))
      ((hf'.comp continuous_TL.measurable).mul (continuous_rL _).measurable.ennreal_ofReal) hc, lintegral_map hf' hc]
    obtain ⟨h1, κ', hκ, h2, h3, h4⟩ := palm_decomp hμ bind_cK herg
    rw [hf] at h4
    have hd : Measurable fun ω => cK μ ω Bs / μ Bs :=
      ((cK μ).measurable_coe measurableSet_Bs).div_const _
    have h5 := hμ.2.1.ae_condExpKernel_eq_of_ergodic h4
      ((withDensity_absolutelyContinuous _ _).ae_le h3)
    have h6 : ∀ᵐ a ∂(μ.withDensity fun a => cK μ a Bs / μ Bs), ∀ᵐ x ∂κ' a, (c x).m = cK μ x := by
      refine Measure.ae_ae_of_ae_comp (κ := κ') (?_ : ∀ᵐ x ∂((μ.withDensity _).bind κ'), _)
      rw [h4]; exact hcm
    have h7 : ∫⁻ x, f (c x) ∂μ =
        ∫⁻ a, ∫⁻ x, f (c x) ∂κ' a ∂(μ.withDensity fun a => cK μ a Bs / μ Bs) := by
      conv_lhs => rw [← h4]
      exact Measure.lintegral_bind κ'.aemeasurable (hf'.comp hc).aemeasurable
    rw [h7, lintegral_withDensity_eq_lintegral_mul
      (g := fun a => ∫⁻ x, f (c x) ∂κ' a) _ hd ((hf'.comp hc).lintegral_kernel)]
    rw [ae_withDensity_iff hd] at h5 h6
    refine lintegral_congr_ae ?_
    filter_upwards [h5, h6, h1, h2, hcm] with ω a1 a2 a3 a4 a5
    have b1 := a1 a3.2
    have b2 := a2 a3.2
    have e1 : ∫⁻ x, f (c x) ∂κ' ω = f (TL (c ω)) := by
      rw [show f (TL (c ω)) = ∫⁻ _, f (TL (c ω)) ∂κ' ω by simp]
      refine lintegral_congr_ae ?_
      filter_upwards [b1, b2] with x c1 c2
      congr 1
      refine LX.ext ?_
      rw [c2, TL_m, a5, ← a4]; exact c1
    have e2 : ENNReal.ofReal (rL (mb μ) (c ω)) = cK μ ω Bs / μ Bs := by
      have g1 := Bs_real hμ
      have g2 := Bs_real a3.1
      rw [hf] at g1
      have hp : 0 < mb μ := by have := (mb_bounds hμ).1; linarith
      rw [rL, mL, TL_m, a5, ← ofReal_measureReal (μ := cK μ ω), ← ofReal_measureReal (μ := μ), g1, g2,
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1; field_simp
    simp only [Pi.mul_apply]
    rw [e1, e2, mul_comm]
  · rw [lintegral_map (hmS S hS) hc]
    conv_rhs => rw [← bind_cK (μ := μ), Measure.bind_apply hS (cK μ).aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hcm] with ω h
    rw [h]

instance : SecondCountableTopology LX := inferInstance

/-- **Theorem 15, the low end.** -/
theorem low_end (hμ : μ ∈ MX) (hf : Palm μ = μ) :
    (∃ ξ : ℤ → LX, (∀ j, TL (ξ j) = ξ (j + 1)) ∧ (∀ j, Ergodic (zsh 1) (ξ j).m) ∧
      Summable (NaturalExtension.cw (rL (mb μ)) ξ)) ∨
    ∃ x : LX, Ergodic (zsh 1) x.m ∧ ∀ U ∈ 𝓝 x, ∀ r > (1 : ℝ), ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      TL^[j] x ∈ U ∧ r⁻¹ < ∏ i ∈ Finset.range j, rL (mb μ) (TL^[i] x) ∧
      ∏ i ∈ Finset.range j, rL (mb μ) (TL^[i] x) < r := by
  obtain ⟨α, hα, he, hns, -⟩ := comp_law hμ hf
  have hl : 0 < mb μ := by have := (mb_bounds hμ).1; linarith
  obtain ⟨P, hP, hP0, H⟩ := exists_flow (α := α) continuous_TL (continuous_rL (mb μ)) (rL_pos hl) hns
  have h0 : ∀ᵐ ξ ∂P, Ergodic (zsh 1) (ξ.1 0).m := by
    rw [← hP0] at he
    exact ae_of_ae_map ((measurable_pi_apply 0).comp measurable_subtype_coe).aemeasurable he
  have h1 : ∀ᵐ ξ ∂P, ∀ j : ℤ, Ergodic (zsh 1) (ξ.1 j).m := ae_all_iff.2 fun j => by
    filter_upwards [H.ae_comp h0 j] with ξ h
    have : (shiftOrbit TL j ξ).1 0 = ξ.1 j := by change ξ.1 (0 + j) = _; rw [zero_add]
    rwa [this] at h
  have h2 : ∀ᵐ ξ ∂P, ∀ (U : TopologicalSpace.countableBasis LX) (k : ℕ),
      (Summable fun j => NaturalExtension.cw (rL (mb μ)) ξ.1 j) ∨ (ξ ∈ (fun ξ : Orbits TL => ξ.1 0) ⁻¹' U.1 →
        ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧ shiftOrbit TL j ξ ∈ (fun ξ : Orbits TL => ξ.1 0) ⁻¹' U.1 ∧
          (1 + 1 / ((k : ℝ) + 1))⁻¹ < NaturalExtension.cw (rL (mb μ)) ξ.1 j ∧
          NaturalExtension.cw (rL (mb μ)) ξ.1 j < 1 + 1 / ((k : ℝ) + 1)) := by
    have := (TopologicalSpace.countable_countableBasis LX).to_subtype
    refine ae_all_iff.2 fun U => ae_all_iff.2 fun k => ?_
    refine H.ae_summable_or_recurrent (((measurable_pi_apply 0).comp measurable_subtype_coe)
      (TopologicalSpace.isOpen_of_mem_countableBasis U.2).measurableSet) ?_
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  obtain ⟨ξ, a1, a2⟩ := (h1.and h2).exists
  by_cases hs : Summable (NaturalExtension.cw (rL (mb μ)) ξ.1)
  · exact .inl ⟨ξ.1, ξ.2, a1, hs⟩
  have hit : ∀ j : ℕ, TL^[j] (ξ.1 0) = ξ.1 j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, ξ.2]; norm_num
  refine .inr ⟨ξ.1 0, a1 0, fun U hU r hr N => ?_⟩
  obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.isBasis_countableBasis LX).mem_nhds_iff.1 hU
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
  obtain ⟨j, b1, b2, b3, b4⟩ := (a2 ⟨V, hV⟩ k).resolve_left hs hxV N
  have b2 : ξ.1 (0 + j) ∈ V := b2
  have e : NaturalExtension.cw (rL (mb μ)) ξ.1 j = ∏ i ∈ Finset.range j, rL (mb μ) (TL^[i] (ξ.1 0)) :=
    Finset.prod_congr rfl fun i _ => by rw [hit]
  rw [e] at b3 b4
  have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  refine ⟨j, b1, hVU (by rw [hit]; rwa [zero_add] at b2), lt_of_le_of_lt ?_ b3, by linarith⟩
  exact inv_anti₀ (by linarith) (by linarith)

end Ray
end DZ
end Kol
