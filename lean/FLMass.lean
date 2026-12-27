import FLTwo
import FLSkew
import KolakoskiCore.DZWitness

/-! free-levels: averages over the ergodic components of Dekking's law.

`Ex Φ` is the average of Φ over the components. `ex_cpl` is invariance under the exchange of the
letters, `ex_palm` the change of law under the derivative, `ex_sym` the fact (M2), and
`lift_null` the fact (M3). -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
open Kol.DZ.Ray (cpl_MX palm_cpl)
open scoped ENNReal
abbrev Law := Measure (ℤ → Bool)
variable {μ ξ η ζ : Law}

/-- An ergodic law on X. -/
def Gd (η : Law) : Prop := η ∈ MX ∧ Ergodic (zsh 1) η

lemma Gd.palm (h : Gd η) : Gd (Palm η) := ⟨MX.palm_mem h.1,FG.palm_ergodic h.1 h.2⟩
lemma Gd.iter (h : Gd η) (i : ℕ) : Gd (Palm^[i] η) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.palm
lemma Gd.cpl (h : Gd η) : Gd (η.map cpl) := ⟨cpl_MX h.1,cpl_ergodic h.2⟩

/-- Two mixtures of ergodic laws with the same barycentre have the same law. -/
theorem law_eq {α : Type*} [MeasurableSpace α] {π : Measure α} {κ : Kernel α (ℤ → Bool)}
    [IsMarkovKernel κ] [IsFiniteMeasure μ] (hμ : MeasurePreserving (zsh 1) μ μ)
    (h : π.bind κ = μ) (he : ∀ᵐ a ∂π, Ergodic (zsh 1) (κ a)) : π.map κ = μ.map (cK μ) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply κ.measurable hs,Measure.map_apply (cK μ).measurable hs]
  have m : MeasurableSet (cK μ ⁻¹' s) := (cK μ).measurable hs
  have z : (π.bind κ) (cK μ ⁻¹' s) = μ (cK μ ⁻¹' s) := congrArg (fun q : Law => q (cK μ ⁻¹' s)) h
  rw [← z,Measure.bind_apply m κ.aemeasurable]
  rw [← lintegral_indicator_one (κ.measurable hs)]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ.ae_condExpKernel_eq_of_ergodic h he] with a ha
  have e : (cK μ ⁻¹' s : Set (ℤ → Bool)) =ᵐ[κ a] {_x | κ a ∈ s} := by
    filter_upwards [ha] with x hx
    have : cK μ x = κ a := hx
    change cK μ x ∈ s ↔ κ a ∈ s; rw [this]
  subst h
  rw [measure_congr e]
  by_cases g : κ a ∈ s
  · simp [g]
  · simp [g]

instance nuP : IsProbabilityMeasure nu := MX.prob nu_mem

/-- The component of Dekking's law. -/
noncomputable def Kp (ω : ℤ → Bool) : Law := cK nu ω

lemma measurable_Kp : Measurable Kp := (cK nu).measurable
lemma kp_good : ∀ᵐ ω ∂nu, Gd (Kp ω) := by
  filter_upwards [cK_mem nu_mem,cK_ergodic nu_mem] with ω a b using ⟨a,b⟩

/-- A property of almost every component holds for almost every derivative of one. -/
lemma kp_palm {p : Law → Prop} (h : ∀ᵐ ω ∂nu, p (Kp ω)) : ∀ᵐ ω ∂nu, p (Palm (Kp ω)) := by
  have key : ∀ (m : Law) (_ : IsFiniteMeasure m), m = nu → ∀ᵐ ω ∂m, p (cmp m ω) := by
    rintro m _ rfl; exact h
  have : IsFiniteMeasure (Palm nu) := by rw [Palm_nu]; infer_instance
  exact palm_components nu_mem (key _ _ Palm_nu)

lemma kp_iter {p : Law → Prop} (h : ∀ᵐ ω ∂nu, p (Kp ω)) (i : ℕ) :
    ∀ᵐ ω ∂nu, p (Palm^[i] (Kp ω)) := by
  induction i generalizing p with
  | zero => exact h
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact ih (p := fun η => p (Palm η)) (kp_palm h)

/-- The average over the components. -/
noncomputable def Ex (Φ : Law → ℝ) : ℝ := ∫ ω, Φ (Kp ω) ∂nu

lemma ex_congr {Φ Ψ : Law → ℝ} (h : ∀ η, Gd η → Φ η = Ψ η) : Ex Φ = Ex Ψ :=
  integral_congr_ae (kp_good.mono fun _ a => h _ a)
lemma ex_congr' {Φ Ψ : Law → ℝ} (h : ∀ᵐ ω ∂nu, Φ (Kp ω) = Ψ (Kp ω)) : Ex Φ = Ex Ψ :=
  integral_congr_ae h

lemma ex_int {Φ : Law → ℝ} (hΦ : Measurable Φ) {C : ℝ} (h : ∀ η, Gd η → |Φ η| ≤ C) :
    Integrable (fun ω => Φ (Kp ω)) nu :=
  .of_bound (hΦ.comp measurable_Kp).aestronglyMeasurable C (kp_good.mono fun _ a => h _ a)

lemma measurable_mapcpl : Measurable fun η : Law => η.map cpl :=
  Measure.measurable_map _ measurable_cpl'

/-- The law of the components is invariant under the exchange of the letters. -/
theorem ex_cpl {Φ : Law → ℝ} (hΦ : Measurable Φ) : Ex (fun η => Φ (η.map cpl)) = Ex Φ := by
  let κ : Kernel (ℤ → Bool) (ℤ → Bool) := (cK nu).map cpl
  have hκ : ∀ a, κ a = (Kp a).map cpl := fun a => Kernel.map_apply _ measurable_cpl' a
  have : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ measurable_cpl'
  have b : nu.bind κ = nu := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS κ.aemeasurable]
    conv_rhs => rw [← nu_cpl,Measure.map_apply measurable_cpl' hS,← bind_cK (μ := nu),
      Measure.bind_apply (measurable_cpl' hS) (cK nu).aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [hκ,Measure.map_apply measurable_cpl' hS]; rfl
  have e := law_eq (μ := nu) nu_mem.2.1 b (kp_good.mono fun a h => by rw [hκ]; exact h.cpl.2)
  have i1 : ∫ η, Φ η ∂(nu.map κ) = ∫ ω, Φ (κ ω) ∂nu :=
    integral_map κ.aemeasurable hΦ.aestronglyMeasurable
  have i2 : ∫ η, Φ η ∂(nu.map (cK nu)) = ∫ ω, Φ (cK nu ω) ∂nu :=
    integral_map (cK nu).aemeasurable hΦ.aestronglyMeasurable
  rw [e] at i1
  unfold Ex
  simp only [← hκ]
  rw [← i1,i2]; rfl

lemma mb_nu : mb nu = 3/2 := by
  have a := freq_add nu_mem
  have b : nu.real {x | x 0 = false} = freq nu := by
    unfold freq
    rw [measureReal_def,measureReal_def]
    conv_lhs => rw [← nu_cpl,Measure.map_apply measurable_cpl' (measurableSet_letter false)]
    congr 2; ext x; simp [cpl]
  unfold mb; rw [b] at a; linarith

/-- The change of law under the derivative. -/
theorem ex_palm {Φ : Law → ℝ} (hΦ : Measurable Φ) :
    Ex (fun η => Φ (Palm η)/mb (Palm η)) = 2/3*Ex Φ := by
  obtain ⟨h1,κ',hm,h2,h3,h4⟩ := palm_decomp nu_mem bind_cK (cK_ergodic nu_mem)
  rw [Palm_nu] at h4
  let w : (ℤ → Bool) → ℝ≥0∞ := fun a => cK nu a Bs/nu Bs
  have hw : Measurable w := ((cK nu).measurable_coe measurableSet_Bs).div_const _
  have e := law_eq (μ := nu) nu_mem.2.1 h4
    ((withDensity_absolutelyContinuous _ _).ae_le h3)
  have i1 : ∫ η, Φ η ∂((nu.withDensity w).map κ') = ∫ ω, Φ (κ' ω) ∂nu.withDensity w :=
    integral_map κ'.aemeasurable hΦ.aestronglyMeasurable
  have i2 : ∫ η, Φ η ∂(nu.map (cK nu)) = ∫ ω, Φ (cK nu ω) ∂nu :=
    integral_map (cK nu).aemeasurable hΦ.aestronglyMeasurable
  have fin : ∀ᵐ a ∂nu, w a < ∞ := .of_forall fun a =>
    ENNReal.div_lt_top (measure_ne_top _ _) (MX.Bs_pos nu_mem)
  rw [e,i2,integral_withDensity_eq_integral_toReal_smul hw fin] at i1
  have q : nu.real Bs = 2/3 := by rw [Bs_real nu_mem,Palm_nu,mb_nu]; norm_num
  change _ = 2/3*∫ ω, Φ (cK nu ω) ∂nu
  rw [i1,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h2,kp_good] with a b c
  have r : (w a).toReal = (mb (Palm (Kp a)))⁻¹/(2/3) := by
    change (cK nu a Bs/nu Bs).toReal = _
    rw [ENNReal.toReal_div,← q,← Bs_real c.1]; rfl
  rw [r,b,smul_eq_mul]
  change Φ (Palm (Kp a))/_ = 2/3*(_*Φ (Palm (Kp a)))
  ring

lemma measurable_mb : Measurable mb := by
  unfold mb freq
  exact measurable_const.add (Measure.measurable_coe (measurableSet_letter true)).ennreal_toReal

lemma measurable_Palm : Measurable (Palm : Law → Law) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [Palm_apply _ hS]
  exact (Measure.measurable_coe measurableSet_Bs).inv.mul
    (Measure.measurable_coe (measurableSet_Bs.inter (measurable_Dz hS)))

lemma mb_cpl (h : η ∈ MX) : mb (η.map cpl) = 3-mb η := by
  have a := freq_add h
  have b : freq (η.map cpl) = η.real {x | x 0 = false} := by
    unfold freq
    rw [measureReal_def,measureReal_def,Measure.map_apply measurable_cpl' (measurableSet_letter true)]
    congr 2; ext x; simp [cpl]
  unfold mb; rw [b]; linarith

/-- The derived average carries the weight e/q. -/
theorem ex_weight {Φ : Law → ℝ} (hΦ : Measurable Φ) :
    Ex (fun η => Φ (Palm η)) = 2/3*Ex (fun η => Φ η*mb η) := by
  rw [← ex_palm (Φ := fun η => Φ η*mb η) (hΦ.mul measurable_mb)]
  refine ex_congr fun η h => ?_
  have := (mb_bounds h.palm.1).1
  change Φ (Palm η) = Φ (Palm η)*mb (Palm η)/mb (Palm η)
  field_simp

/-- (M2): averages of exchange-invariant functions do not change under the derivative. -/
theorem ex_sym {Φ : Law → ℝ} (hΦ : Measurable Φ) {C : ℝ} (hb : ∀ η, Gd η → |Φ η| ≤ C)
    (hs : ∀ η, Gd η → Φ (η.map cpl) = Φ η) : Ex (fun η => Φ (Palm η)) = Ex Φ := by
  have m : Measurable fun η => Φ η*mb η := hΦ.mul measurable_mb
  have b : ∀ η, Gd η → |Φ η*mb η| ≤ C*2 := fun η h => by
    have := mb_bounds h.1
    rw [abs_mul,abs_of_pos (a := mb η) (by linarith)]
    exact mul_le_mul (hb η h) (by linarith) (by linarith) ((abs_nonneg _).trans (hb η h))
  have a := ex_cpl m
  have c : Ex (fun η => Φ (η.map cpl)*mb (η.map cpl)) = Ex (fun η => 3*Φ η-Φ η*mb η) :=
    ex_congr fun η h => by
      rw [hs η h,mb_cpl h.1]; ring
  have d : Ex (fun η => 3*Φ η-Φ η*mb η) = 3*Ex Φ-Ex (fun η => Φ η*mb η) := by
    unfold Ex
    rw [integral_sub ((ex_int hΦ hb).const_mul 3) (ex_int m b),integral_const_mul]
  rw [ex_weight hΦ]
  rw [c,d] at a
  linarith

/-! ### Null sets and lifts -/

/-- The points one of whose lifts lies in Z. -/
def dn (Z : Set (ℤ → Bool)) : Set (ℤ → Bool) := {y | lf false y ∈ Z ∨ lf true y ∈ Z}

lemma measurableSet_dn {Z : Set (ℤ → Bool)} (hZ : MeasurableSet Z) : MeasurableSet (dn Z) :=
  (measurable_lf false hZ).union (measurable_lf true hZ)

lemma ext_nu : FG.ext nu = nu := by
  refine eq_nu (ext_mem nu_mem) fun j => ?_
  cases j with
  | zero => exact ext_cpl nu_mem
  | succ j => rw [Function.iterate_succ_apply,Palm_ext nu_mem]; exact nu_allSym j

/-- (M3), one step: the derived set of a null set is null. -/
theorem dn_null {Z : Set (ℤ → Bool)} (hZ : MeasurableSet Z) (h : nu Z = 0) : nu (dn Z) = 0 := by
  have a : FG.ext nu Z = 0 := by rw [ext_nu,h]
  rw [FG.ext,smul_apply,smul_eq_mul,mul_eq_zero,ext0_apply hZ] at a
  rcases a with a | a
  · exact absurd (ENNReal.inv_eq_zero.1 a) (ext0_univ nu_mem).2
  · simp only [add_eq_zero] at a
    exact measure_union_null a.1.1 a.1.2

/-- A law carried by Z has its derivative carried by the derived set. -/
lemma dn_lift (hξ : ξ ∈ MX) {Z : Set (ℤ → Bool)} (hZ : MeasurableSet Z) (h : ξ Zᶜ = 0) :
    Palm ξ (dn Z)ᶜ = 0 := by
  have a : ∀ᵐ x ∂mB ξ, x ∈ Z := (base_ae hξ).2 ((ae_iff.2 h : ∀ᵐ x ∂ξ, x ∈ Z).mono fun _ a _ => a)
  have b : ∀ᵐ x ∂mB ξ, Dz x ∈ dn Z := by
    filter_upwards [a,ae_Q hξ] with x a b
    have e := lf_Dz b
    cases c : x 0
    · rw [c] at e; left; rwa [e]
    · rw [c] at e; right; rwa [e]
  exact ae_iff.1 ((palm_ae (measurableSet_dn hZ)).2 b)

lemma dn_iter {Z : Set (ℤ → Bool)} (hZ : MeasurableSet Z) (k : ℕ) :
    MeasurableSet (dn^[k] Z) ∧ (nu Z = 0 → nu (dn^[k] Z) = 0) ∧
      ∀ ξ ∈ MX, ξ Zᶜ = 0 → Palm^[k] ξ (dn^[k] Z)ᶜ = 0 := by
  induction k with
  | zero => exact ⟨hZ,id,fun _ _ => id⟩
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    simp only [Function.iterate_succ_apply']
    exact ⟨measurableSet_dn a,fun h => dn_null a (b h),fun ξ hξ h =>
      dn_lift (MX.iterate_palm hξ k) a (c ξ hξ h)⟩

/-- Almost every component gives a null set mass zero. -/
lemma kp_null {Z : Set (ℤ → Bool)} (hZ : MeasurableSet Z) (h : nu Z = 0) :
    ∀ᵐ ω ∂nu, Kp ω Z = 0 := by
  have a : nu.bind (cK nu) Z = 0 := by rw [bind_cK,h]
  rw [Measure.bind_apply hZ (cK nu).aemeasurable,
    lintegral_eq_zero_iff ((cK nu).measurable_coe hZ)] at a
  exact a

/-- (M3): almost no component has a repeated lift that is carried by a null set. -/
theorem lift_null {Z : Set (ℤ → Bool)} (hZ : MeasurableSet Z) (h : nu Z = 0) :
    ∀ᵐ ω ∂nu, ∀ k, ∀ ξ ∈ MX, Palm^[k] ξ = Kp ω → ξ Zᶜ ≠ 0 := by
  filter_upwards [ae_all_iff.2 fun k => kp_null (dn_iter hZ k).1 ((dn_iter hZ k).2.1 h)]
    with ω a k ξ hξ e z
  have b := (dn_iter hZ k).2.2 ξ hξ z
  rw [e] at b
  have := MX.prob (e ▸ MX.iterate_palm hξ k : Kp ω ∈ MX)
  have c := measure_add_measure_compl (μ := Kp ω) (dn_iter hZ k).1
  rw [a k,b,add_zero,measure_univ] at c
  exact zero_ne_one c

#print axioms ex_cpl
#print axioms ex_palm
#print axioms ex_sym
#print axioms lift_null
end Kol.FL
