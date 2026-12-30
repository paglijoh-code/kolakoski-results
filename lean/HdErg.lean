import Foundations

/-!
# measures/history-density: Birkhoff's theorem and Kac's inequality without ergodicity

`Kz f μ x` is the law of the ergodic component of x.
* `birk`: the averages of an integrable function converge to its mean under `Kz f μ x`.
* `kac`: over the points of A in an invariant set J, the mean of (return time to A)·(mass of A in the component)
  is at most the mass of A ∩ J.
-/

namespace Kol.Hd
open MeasureTheory Set Filter Topology ProbabilityTheory
open MeasurableSpace (invariants invariants_le measurableSet_invariants)
open scoped ENNReal

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X] {f : X → X} {μ : Measure X} [IsFiniteMeasure μ]

noncomputable def Kz (f : X → X) (μ : Measure X) [IsFiniteMeasure μ] : Kernel X X :=
  ⟨fun ω => condExpKernel μ (invariants f) ω,
    (condExpKernel μ (invariants f)).measurable.mono (invariants_le f) le_rfl⟩
instance : IsMarkovKernel (Kz f μ) := ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (condExpKernel μ (invariants f) ω))⟩

lemma Kz_bind : μ.bind (Kz f μ) = μ := bind_condExpKernel_invariants f
lemma Kz_erg (hf : MeasurePreserving f μ μ) : ∀ᵐ ω ∂μ, Ergodic f (Kz f μ ω) := hf.ae_ergodic_condExpKernel
lemma Kz_eq (hf : MeasurePreserving f μ μ) : ∀ᵐ ω ∂μ, ∀ᵐ x ∂Kz f μ ω, Kz f μ x = Kz f μ ω :=
  hf.ae_condExpKernel_eq_of_ergodic Kz_bind (Kz_erg hf)

omit [StandardBorelSpace X] in
lemma inv_eq {g : X → X} (h : Function.LeftInverse g f) (h' : Function.RightInverse g f) :
    invariants f = invariants g := by
  refine MeasurableSpace.ext fun s => ?_
  rw [measurableSet_invariants,measurableSet_invariants]
  refine and_congr Iff.rfl ⟨fun e => ?_,fun e => ?_⟩
  · conv_lhs => rw [← e]
    ext x; simp only [mem_preimage]; rw [h' x]
  · conv_lhs => rw [← e]
    ext x; simp only [mem_preimage]; rw [h x]
lemma Kz_symm {g : X → X} (h : Function.LeftInverse g f) (h' : Function.RightInverse g f) (x : X) :
    Kz f μ x = Kz g μ x := by
  show condExpKernel μ (invariants f) x = condExpKernel μ (invariants g) x
  rw [inv_eq h h']

lemma of_comp {p : X → Prop} (m : MeasurableSet {x | p x}) (h : ∀ᵐ ω ∂μ, ∀ᵐ x ∂Kz f μ ω, p x) : ∀ᵐ x ∂μ, p x := by
  have : ∀ᵐ x ∂μ.bind (Kz f μ), p x := Measure.ae_comp_of_ae_ae m h
  rwa [Kz_bind] at this

lemma split {F : X → ℝ≥0∞} (m : Measurable F) : ∫⁻ x, F x ∂μ = ∫⁻ ω, ∫⁻ x, F x ∂Kz f μ ω ∂μ := by
  have := Measure.lintegral_bind (m := μ) (μ := Kz f μ) (Kernel.aemeasurable _) m.aemeasurable
  rwa [Kz_bind] at this
lemma split_set {B : Set X} (m : MeasurableSet B) : μ B = ∫⁻ ω, Kz f μ ω B ∂μ := by
  have := Measure.bind_apply (m := μ) (f := Kz f μ) m (Kernel.aemeasurable _)
  rwa [Kz_bind] at this

theorem birk (hf : MeasurePreserving f μ μ) {g : X → ℝ} (hg : Measurable g) (gi : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => birkhoffAverage ℝ f g n x) atTop (𝓝 (∫ y, g y ∂Kz f μ x)) := by
  have ma (n : ℕ) : Measurable (birkhoffAverage ℝ f g n) := measurable_birkhoffAverage hf.measurable hg n
  have ml : Measurable fun x => ∫ y, g y ∂Kz f μ x := hg.stronglyMeasurable.integral_kernel.measurable
  refine of_comp (f := f) (measurableSet_tendsto_fun ma ml) ?_
  have gi' : ∀ᵐ ω ∂μ, Integrable g (Kz f μ ω) := gi.condExpKernel_ae
  filter_upwards [Kz_erg hf,Kz_eq hf,gi'] with ω e k i
  filter_upwards [e.ae_tendsto_birkhoffAverage i,k] with x a b
  rwa [b]

theorem kac (hf : MeasurePreserving f μ μ) {A J : Set X} (hA : MeasurableSet A) (hJ : MeasurableSet J)
    (inv : f ⁻¹' J = J) :
    ∫⁻ x in A ∩ J, Kz f μ x A*(returnTime f A x : ℝ≥0∞) ∂μ ≤ μ (A ∩ J) := by
  have mr : Measurable fun x => (returnTime f A x : ℝ≥0∞) :=
    measurable_from_top.comp (measurable_returnTime hf.measurable hA)
  have mF : Measurable ((A ∩ J).indicator fun x => Kz f μ x A*(returnTime f A x : ℝ≥0∞)) :=
    ((Kernel.measurable_coe _ hA).mul mr).indicator (hA.inter hJ)
  rw [← lintegral_indicator (hA.inter hJ),split (f := f) mF,split_set (f := f) (hA.inter hJ)]
  refine lintegral_mono_ae ?_
  filter_upwards [Kz_erg hf,Kz_eq hf] with ω e k
  rw [lintegral_indicator (hA.inter hJ)]
  rcases e.toPreErgodic.ae_empty_or_univ hJ.nullMeasurableSet (by rw [inv]) with z | o
  · have : Kz f μ ω (A ∩ J) = 0 := measure_mono_null inter_subset_right (ae_eq_empty.1 z)
    rw [Measure.restrict_eq_zero.2 this]; simp
  · have a : (A ∩ J : Set X) =ᵐ[Kz f μ ω] A := by
      filter_upwards [eventuallyEqSet_univ.1 o] with x hx
      exact ⟨fun h => h.1,fun h => ⟨h,hx⟩⟩
    rw [Measure.restrict_congr_set a,measure_congr a]
    calc _ = ∫⁻ x in A, Kz f μ ω A*(returnTime f A x : ℝ≥0∞) ∂Kz f μ ω :=
          lintegral_congr_ae (ae_restrict_of_ae (k.mono fun x hx => by rw [hx]))
      _ = Kz f μ ω A*Kz f μ ω (hitSet f A) := by
          rw [lintegral_const_mul _ mr,lintegral_returnTime e.toMeasurePreserving hA]
      _ ≤ _ := mul_le_of_le_one_right' prob_le_one

end Kol.Hd
