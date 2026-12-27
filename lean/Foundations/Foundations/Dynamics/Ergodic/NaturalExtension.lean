/-
Copyright (c) 2026 Johnny Paglino. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Paglino
-/
module

public import Foundations.Dynamics.Ergodic.EmpiricalLimit
public import Foundations.Dynamics.Ergodic.RatioRecurrence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# The natural extension of a nonsingular continuous map

Let `T` be a continuous self-map of a compact metrizable space with a probability `α`, and let
`ρ > 0` be continuous with `∫ f (T x) ρ x ∂α = ∫ f ∂α` for all `f ≥ 0`.  The two-sided orbits
`{ξ : ℤ → X | T (ξ j) = ξ (j + 1)}` carry a probability `P` whose zeroth coordinate has law `α`, and
the shift is nonsingular for `P` with cocycle `ρ (ξ 0)`.

* `NaturalExtension.cw`: the cocycle, `cw (j + 1) = cw j * ρ (ξ j)`, `cw 0 = 1`.
* `NaturalExtension.exists_flow`: existence of `P`.

`P` is a weak limit of the laws of the orbits started at time `-n`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace MeasureTheory

namespace NaturalExtension

variable {X : Type*} {T : X → X} {ρ : X → ℝ}

/-- The two-sided orbits of `T`. -/
def Orbits (T : X → X) : Set (ℤ → X) := {ξ | ∀ j, T (ξ j) = ξ (j + 1)}

/-- The cocycle along a two-sided sequence. -/
noncomputable def cw (ρ : X → ℝ) (ξ : ℤ → X) : ℤ → ℝ
  | Int.ofNat n => ∏ i ∈ Finset.range n, ρ (ξ i)
  | Int.negSucc n => (∏ i ∈ Finset.range (n + 1), ρ (ξ (-(i + 1 : ℤ))))⁻¹

lemma cw_zero (ξ : ℤ → X) : cw ρ ξ 0 = 1 := Finset.prod_range_zero _

lemma cw_pos (h : ∀ x, 0 < ρ x) (ξ : ℤ → X) : ∀ j, 0 < cw ρ ξ j
  | Int.ofNat _ => Finset.prod_pos fun _ _ => h _
  | Int.negSucc _ => inv_pos.2 (Finset.prod_pos fun _ _ => h _)

lemma cw_succ (h : ∀ x, 0 < ρ x) (ξ : ℤ → X) : ∀ j, cw ρ ξ (j + 1) = cw ρ ξ j * ρ (ξ j)
  | Int.ofNat n => Finset.prod_range_succ _ _
  | Int.negSucc 0 => by
      change ∏ i ∈ Finset.range 0, ρ (ξ i) = (∏ i ∈ Finset.range 1, ρ (ξ (-(i + 1 : ℤ))))⁻¹ * _
      rw [Finset.prod_range_zero, Finset.prod_range_one]
      exact (inv_mul_cancel₀ (h _).ne').symm
  | Int.negSucc (n + 1) => by
      change (∏ i ∈ Finset.range (n + 1), ρ (ξ (-(i + 1 : ℤ))))⁻¹ =
        (∏ i ∈ Finset.range (n + 1 + 1), ρ (ξ (-(i + 1 : ℤ))))⁻¹ * _
      rw [Finset.prod_range_succ _ (n + 1), mul_inv, mul_assoc,
        show Int.negSucc (n + 1) = -(((n + 1 : ℕ) : ℤ) + 1) from by omega,
        inv_mul_cancel₀ (h _).ne', mul_one]

lemma cw_add (h : ∀ x, 0 < ρ x) (ξ : ℤ → X) (i j : ℤ) :
    cw ρ ξ (i + j) = cw ρ ξ i * cw ρ (fun k => ξ (k + i)) j := by
  induction j using Int.induction_on with
  | zero => rw [add_zero, cw_zero, mul_one]
  | succ n ih => rw [← add_assoc, cw_succ h, cw_succ h, ih, mul_assoc, add_comm (n : ℤ) i]
  | pred n ih =>
    have h1 := cw_succ h ξ (i + (-n - 1))
    have h2 := cw_succ h (fun k => ξ (k + i)) (-n - 1)
    rw [show i + (-(n : ℤ) - 1) + 1 = i + -n by ring, ih] at h1
    rw [sub_add_cancel] at h2
    rw [h2, ← mul_assoc, show (-(n : ℤ) - 1) + i = i + (-n - 1) by ring] at h1
    exact (mul_right_cancel₀ (h _).ne' h1).symm

variable [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X] in
lemma measurable_cw (hρ : Measurable ρ) : ∀ j, Measurable fun ξ : ℤ → X => cw ρ ξ j
  | Int.ofNat _ => Finset.measurable_fun_prod _ fun _ _ => hρ.comp (measurable_pi_apply _)
  | Int.negSucc _ => (Finset.measurable_fun_prod _ fun _ _ => hρ.comp (measurable_pi_apply _)).inv

/-- The orbit started at `p` at time `-n`. -/
def orb (T : X → X) (n : ℕ) (p : X) : ℤ → X := fun j => T^[(n + j).toNat] p

/-- Forget the coordinates before `-K`. -/
def trunc (K : ℕ) (y : ℤ → X) : ℤ → X := fun j => y (max j (-K))

/-- The density at time `-n`. -/
noncomputable def dens (T : X → X) (ρ : X → ℝ) (n : ℕ) (p : X) : ℝ :=
  ∏ i ∈ Finset.range n, ρ (T^[i] p)

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_orb (hT : Continuous T) (n : ℕ) : Continuous (orb T n) :=
  continuous_pi fun _ => hT.iterate _

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_trunc (K : ℕ) : Continuous (trunc (X := X) K) :=
  continuous_pi fun _ => continuous_apply _

omit [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma continuous_dens (hT : Continuous T) (hρ : Continuous ρ) (n : ℕ) : Continuous (dens T ρ n) :=
  continuous_finsetProd _ fun _ _ => hρ.comp (hT.iterate _)

section
omit [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma dens_nonneg (h : ∀ x, 0 < ρ x) (n : ℕ) (p : X) : 0 ≤ dens T ρ n p :=
  Finset.prod_nonneg fun _ _ => (h _).le

lemma dens_succ (n : ℕ) (p : X) : dens T ρ (n + 1) p = ρ p * dens T ρ n (T p) := by
  rw [dens, Finset.prod_range_succ', mul_comm]; rfl

lemma dens_succ' (n : ℕ) (p : X) : dens T ρ (n + 1) p = dens T ρ n p * ρ (orb T n p 0) := by
  rw [dens, Finset.prod_range_succ, orb, add_zero, Int.toNat_natCast]; rfl

lemma trunc_orb {K n : ℕ} (hn : K ≤ n) (p : X) :
    trunc K (orb T (n + 1) p) = trunc K (orb T n (T p)) := by
  funext j
  simp only [trunc, orb]
  rw [← Function.iterate_succ_apply]
  congr 2
  omega

lemma orb_succ (n : ℕ) (p : X) : (fun j => orb T n p (j + 1)) = orb T (n + 1) p := by
  funext j; simp only [orb]; congr 1; congr 1; push_cast; ring

end

/-- The product is metrizable. -/
instance metrizableSpace_int : TopologicalSpace.MetrizableSpace (ℤ → X) :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable _

variable {α : Measure X} [IsProbabilityMeasure α]

/-- The law of the two-sided orbits, before restriction to orbits. -/
theorem exists_law (hT : Continuous T) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (h : ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (T x) * ENNReal.ofReal (ρ x) ∂α = ∫⁻ x, f x ∂α) :
    ∃ P : Measure (ℤ → X), IsProbabilityMeasure P ∧
      ∀ (K n : ℕ), K ≤ n → ∀ f : (ℤ → X) → ℝ≥0∞, Measurable f →
        ∫⁻ y, f (trunc K y) ∂P =
          ∫⁻ p, f (trunc K (orb T n p)) * ENNReal.ofReal (dens T ρ n p) ∂α := by
  have hTm := hT.measurable
  have hdm : ∀ n, Measurable fun p => ENNReal.ofReal (dens T ρ n p) := fun n =>
    (continuous_dens hT hρ n).measurable.ennreal_ofReal
  let Q : ℕ → Measure (ℤ → X) := fun n =>
    (α.withDensity fun p => ENNReal.ofReal (dens T ρ n p)).map (orb T n)
  have hQ : ∀ n (f : (ℤ → X) → ℝ≥0∞), Measurable f → ∫⁻ y, f y ∂Q n =
      ∫⁻ p, f (orb T n p) * ENNReal.ofReal (dens T ρ n p) ∂α := fun n f hf => by
    rw [lintegral_map hf (continuous_orb hT n).measurable,
      lintegral_withDensity_eq_lintegral_mul (g := fun p => f (orb T n p)) _ (hdm n)
        (hf.comp (continuous_orb hT n).measurable)]
    exact lintegral_congr fun p => mul_comm _ _
  have hstep : ∀ K n, K ≤ n → ∀ f : (ℤ → X) → ℝ≥0∞, Measurable f →
      ∫⁻ y, f (trunc K y) ∂Q (n + 1) = ∫⁻ y, f (trunc K y) ∂Q n := fun K n hn f hf => by
    have hf' : Measurable fun y => f (trunc K y) := hf.comp (continuous_trunc K).measurable
    rw [hQ _ _ hf', hQ _ _ hf', ← h (fun p => f (trunc K (orb T n p)) *
      ENNReal.ofReal (dens T ρ n p)) ((hf'.comp (continuous_orb hT n).measurable).mul (hdm n))]
    refine lintegral_congr fun p => ?_
    rw [trunc_orb hn, dens_succ, ENNReal.ofReal_mul (hpos p).le, mul_assoc,
      mul_comm (ENNReal.ofReal (ρ p))]
  have hconst : ∀ K n, K ≤ n → ∀ f : (ℤ → X) → ℝ≥0∞, Measurable f →
      ∫⁻ y, f (trunc K y) ∂Q n = ∫⁻ y, f (trunc K y) ∂Q K := fun K n hn f hf => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [hstep K n hn f hf, ih]
  have hprob : ∀ n, IsProbabilityMeasure (Q n) := fun n => ⟨by
    have h1 := hconst 0 n (Nat.zero_le _) (fun _ => 1) measurable_const
    rw [lintegral_one, hQ 0 _ measurable_const] at h1
    rw [h1]; simp [dens]⟩
  obtain ⟨P, U, hU, hP⟩ := exists_weakLimit fun n => (⟨Q n, hprob n⟩ : ProbabilityMeasure (ℤ → X))
  refine ⟨P, inferInstance, fun K n hn f hf => ?_⟩
  have hmap : (P : Measure (ℤ → X)).map (trunc K) = (Q K).map (trunc K) := by
    have := Measure.isFiniteMeasure_map (P : Measure (ℤ → X)) (trunc K)
    have := hprob K
    have := Measure.isFiniteMeasure_map (Q K) (trunc K)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have hc := (continuous_trunc (X := X) K)
    rw [integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable]
    refine tendsto_nhds_unique (hP _ (g.continuous.comp hc))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU (eventually_ge_atTop K)] with n hn
    have e : (Q n).map (trunc K) = (Q K).map (trunc K) := by
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf hc.measurable, lintegral_map hf hc.measurable, hconst K n hn f hf]
    simp only [ProbabilityMeasure.coe_mk]
    rw [← integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable,
      ← integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable, e]
  have hc := (continuous_trunc (X := X) K).measurable
  rw [← hQ n (fun y => f (trunc K y)) (hf.comp hc)]
  rw [hconst K n hn f hf, ← lintegral_map hf hc, hmap, lintegral_map hf hc]

/-- Two finite measures with the same truncations agree. -/
lemma eq_of_trunc {P Q : Measure (ℤ → X)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ K : ℕ, P.map (trunc K) = Q.map (trunc K)) : P = Q := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have key : ∀ (R : Measure (ℤ → X)) [IsFiniteMeasure R],
      Tendsto (fun K : ℕ => ∫ y, g (trunc K y) ∂R) atTop (𝓝 (∫ y, g y ∂R)) := fun R _ => by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun K => (g.continuous.comp (continuous_trunc K)).aestronglyMeasurable)
      (integrable_const _) (fun K => .of_forall fun y => g.norm_coe_le_norm _)
      (.of_forall fun y => (g.continuous.tendsto y).comp (tendsto_pi_nhds.2 fun j => ?_))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j.natAbs] with K hK
    simp only [trunc]; congr 1; omega
  refine tendsto_nhds_unique ((key P).congr fun K => ?_) (key Q)
  have hc := (continuous_trunc (X := X) K)
  rw [← integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    ← integral_map hc.measurable.aemeasurable g.continuous.aestronglyMeasurable, h]

/-- The shift on two-sided orbits. -/
def shiftOrbit (T : X → X) (j : ℤ) (ξ : Orbits T) : Orbits T :=
  ⟨fun k => ξ.1 (k + j), fun k => by
    rw [ξ.2 (k + j), add_right_comm]⟩

/-- **The natural extension of a nonsingular map.** -/
theorem exists_flow (hT : Continuous T) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (h : ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (T x) * ENNReal.ofReal (ρ x) ∂α = ∫⁻ x, f x ∂α) :
    ∃ P : Measure (Orbits T), IsProbabilityMeasure P ∧ P.map (fun ξ => ξ.1 0) = α ∧
      NonsingularFlow P (shiftOrbit T) fun j ξ => cw ρ ξ.1 j := by
  obtain ⟨P, hP, hPK⟩ := exists_law hT hρ hpos h
  -- the shift identity
  have hsm : ∀ j : ℤ, Measurable fun (y : ℤ → X) k => y (k + j) := fun j =>
    measurable_pi_iff.2 fun k => measurable_pi_apply _
  have hr0 : Measurable fun y : ℤ → X => ENNReal.ofReal (ρ (y 0)) :=
    (hρ.measurable.comp (measurable_pi_apply 0)).ennreal_ofReal
  have hone : ∀ f : (ℤ → X) → ℝ≥0∞, Measurable f →
      ∫⁻ y, f (fun k => y (k + 1)) * ENNReal.ofReal (ρ (y 0)) ∂P = ∫⁻ y, f y ∂P := by
    have hK : ∀ (K : ℕ) (f : (ℤ → X) → ℝ≥0∞), Measurable f →
        ∫⁻ y, f (trunc K fun k => y (k + 1)) * ENNReal.ofReal (ρ (y 0)) ∂P =
          ∫⁻ y, f (trunc K y) ∂P := fun K f hf => by
      have hc := (continuous_trunc (X := X) K).measurable
      have h1 := hPK K K le_rfl (fun y => f (trunc K fun k => y (k + 1)) * ENNReal.ofReal (ρ (y 0)))
        (((hf.comp hc).comp (hsm 1)).mul hr0)
      have e : ∀ y : ℤ → X, (trunc K fun k => trunc K y (k + 1)) = trunc K fun k => y (k + 1) :=
        fun y => by funext j; simp only [trunc]; congr 1; omega
      have e' : ∀ y : ℤ → X, trunc K y 0 = y 0 := fun y => by simp only [trunc]; congr 1; omega
      simp only [e, e'] at h1
      rw [h1, hPK K (K + 1) (Nat.le_succ _) f hf]
      refine lintegral_congr fun p => ?_
      rw [orb_succ, dens_succ', ENNReal.ofReal_mul (dens_nonneg hpos _ _), mul_assoc,
        mul_comm (ENNReal.ofReal (ρ _))]
    let Q := (P.withDensity fun y => ENNReal.ofReal (ρ (y 0))).map fun (y : ℤ → X) k => y (k + 1)
    have hQ : ∀ f : (ℤ → X) → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂Q =
        ∫⁻ y, f (fun k => y (k + 1)) * ENNReal.ofReal (ρ (y 0)) ∂P := fun f hf => by
      rw [lintegral_map hf (hsm 1), lintegral_withDensity_eq_lintegral_mul
        (g := fun y => f fun k => y (k + 1)) _ hr0 (hf.comp (hsm 1))]
      exact lintegral_congr fun p => mul_comm _ _
    have hQf : IsFiniteMeasure Q := ⟨by
      have h1 : Q univ = 1 := by
        rw [← lintegral_one, hQ _ measurable_const, hK 0 (fun _ => 1) measurable_const,
          lintegral_one, measure_univ]
      rw [h1]; exact ENNReal.one_lt_top⟩
    have hPQ : Q = P := eq_of_trunc fun K => by
      have hc := (continuous_trunc (X := X) K).measurable
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf hc, lintegral_map hf hc, hQ (fun y => f (trunc K y)) (hf.comp hc)]
      exact hK K f hf
    intro f hf
    rw [← hQ f hf, hPQ]
  -- the orbits carry the law
  have hOm : MeasurableSet (Orbits T) := by
    have : Orbits T = ⋂ j : ℤ, {y : ℤ → X | T (y j) = y (j + 1)} := by ext; simp [Orbits]
    rw [this]
    exact .iInter fun j => (isClosed_eq (hT.comp (continuous_apply j))
      (continuous_apply (j + 1))).measurableSet
  have hO : ∀ᵐ y ∂P, y ∈ Orbits T := by
    refine ae_all_iff.2 fun j => ?_
    have hm : MeasurableSet {y : ℤ → X | T (y j) = y (j + 1)}ᶜ :=
      (isClosed_eq (hT.comp (continuous_apply j)) (continuous_apply (j + 1))).measurableSet.compl
    have h1 := hPK (j.natAbs) (j.natAbs) le_rfl _ ((measurable_one (α := ℝ≥0∞)).indicator hm)
    have e : ∀ y : ℤ → X, {y : ℤ → X | T (y j) = y (j + 1)}ᶜ.indicator (1 : (ℤ → X) → ℝ≥0∞)
        (trunc j.natAbs y) = {y : ℤ → X | T (y j) = y (j + 1)}ᶜ.indicator 1 y := fun y => by
      have e1 : trunc j.natAbs y j = y j := by simp only [trunc]; congr 1; omega
      have e2 : trunc j.natAbs y (j + 1) = y (j + 1) := by simp only [trunc]; congr 1; omega
      have e3 : trunc j.natAbs y ∈ {y : ℤ → X | T (y j) = y (j + 1)}ᶜ ↔
          y ∈ {y : ℤ → X | T (y j) = y (j + 1)}ᶜ := by
        change ¬ T (trunc j.natAbs y j) = trunc j.natAbs y (j + 1) ↔ ¬ T (y j) = y (j + 1)
        rw [e1, e2]
      by_cases h : y ∈ {y : ℤ → X | T (y j) = y (j + 1)}ᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e3.2 h)]; rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e3.1 h)]
    simp only [e] at h1
    rw [lintegral_indicator_one hm] at h1
    refine h1.trans ((lintegral_congr fun p => ?_).trans lintegral_zero)
    rw [Set.indicator_of_notMem, zero_mul]
    refine not_not.2 ?_
    change T (T^[_] p) = T^[_] p
    rw [← Function.iterate_succ_apply' T]
    congr 2; omega
  let P₀ : Measure (Orbits T) := P.comap Subtype.val
  have hP₀ : ∀ f : (ℤ → X) → ℝ≥0∞, ∫⁻ x, f x.1 ∂P₀ = ∫⁻ y, f y ∂P := fun f => by
    rw [lintegral_subtype_comap hOm f, Measure.restrict_eq_self_of_ae_mem hO]
  have hprob : IsProbabilityMeasure P₀ := ⟨by
    rw [← lintegral_one, hP₀ fun _ => 1, lintegral_one, measure_univ]⟩
  refine ⟨P₀, hprob, Measure.ext_of_lintegral _ fun f hf => ?_, ?_⟩
  · rw [lintegral_map hf ((measurable_pi_apply 0).comp measurable_subtype_coe)]
    refine (hP₀ fun y => f (y 0)).trans ?_
    have h1 := hPK 0 0 le_rfl (fun y => f (y 0)) (hf.comp (measurable_pi_apply 0))
    simpa [trunc, orb, dens] using h1
  have hwm : ∀ j, Measurable fun ξ : Orbits T => cw ρ ξ.1 j := fun j =>
    (measurable_cw hρ.measurable j).comp measurable_subtype_coe
  have hφm : ∀ j, Measurable (shiftOrbit T j) := fun j =>
    ((hsm j).comp measurable_subtype_coe).subtype_mk
  have hadd : ∀ i j x, shiftOrbit T (i + j) x = shiftOrbit T j (shiftOrbit T i x) :=
    fun i j x => Subtype.ext (funext fun k => by
      change x.1 (k + (i + j)) = x.1 (k + j + i); rw [add_assoc, add_comm j])
  have hz : ∀ x, shiftOrbit T 0 x = x := fun x => Subtype.ext (funext fun k => by
    change x.1 _ = x.1 _; rw [add_zero])
  have hco : ∀ (i j : ℤ) (x : Orbits T), cw ρ x.1 (i + j) = cw ρ x.1 i * cw ρ (shiftOrbit T i x).1 j :=
    fun i j x => cw_add hpos x.1 i j
  have h1' : ∀ f : Orbits T → ℝ≥0∞, Measurable f →
      ∫⁻ x, f (shiftOrbit T 1 x) * ENNReal.ofReal (cw ρ x.1 1) ∂P₀ = ∫⁻ x, f x ∂P₀ := fun f hf => by
    have hem := MeasurableEmbedding.subtype_coe hOm
    let F : (ℤ → X) → ℝ≥0∞ := Function.extend Subtype.val f 0
    have hF : Measurable F := hem.measurable_extend hf measurable_const
    have hFe : ∀ x : Orbits T, F x.1 = f x := fun x => Subtype.val_injective.extend_apply _ _ _
    have h2 := hone F hF
    rw [← hP₀, ← hP₀] at h2
    simp only [hFe] at h2
    rw [← h2]
    refine lintegral_congr fun x => ?_
    rw [← hFe (shiftOrbit T 1 x)]
    have : cw ρ x.1 1 = ρ (x.1 0) := by
      have := cw_succ hpos x.1 0
      rwa [cw_zero, one_mul, zero_add] at this
    rw [this]; rfl
  have hnat : ∀ (n : ℕ) (f : Orbits T → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (shiftOrbit T n x) * ENNReal.ofReal (cw ρ x.1 n) ∂P₀ = ∫⁻ x, f x ∂P₀ := by
    intro n
    induction n with
    | zero =>
      intro f _
      refine lintegral_congr fun x => ?_
      rw [Nat.cast_zero, hz, cw_zero, ENNReal.ofReal_one, mul_one]
    | succ n ih =>
      intro f hf
      rw [← ih f hf, ← h1' (fun x => f (shiftOrbit T n x) * ENNReal.ofReal (cw ρ x.1 n))
        ((hf.comp (hφm n)).mul (hwm n).ennreal_ofReal)]
      refine lintegral_congr fun x => ?_
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, hadd, hco,
        ENNReal.ofReal_mul (cw_pos hpos _ _).le, mul_assoc, mul_comm (ENNReal.ofReal (cw ρ x.1 1))]
  refine ⟨hadd, hz, hφm, hwm, fun j x => cw_pos hpos _ _, hco, fun j f hf => ?_⟩
  rcases le_total 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    exact hnat n f hf
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    rw [← hnat n (fun x => f (shiftOrbit T j x) * ENNReal.ofReal (cw ρ x.1 j))
      ((hf.comp (hφm j)).mul (hwm j).ennreal_ofReal)]
    refine lintegral_congr fun x => ?_
    have h2 := hco n j x
    rw [← hn, neg_add_cancel, cw_zero] at h2
    rw [← hn, ← hadd, neg_add_cancel, hz, mul_assoc, ← ENNReal.ofReal_mul (cw_pos hpos _ _).le,
      mul_comm (cw ρ _ j), ← h2, ENNReal.ofReal_one, mul_one]

end NaturalExtension

end MeasureTheory
