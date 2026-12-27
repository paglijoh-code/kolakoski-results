import KolakoskiCore.HellingerMarkovThm
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# hellinger-markov: the Theorem as published

`hellinger_markov`: `P` a Markov kernel on any measurable space, `p s = p 0 P^s`, all `p s`
equivalent to `p 0`, `D_s = ∫ (√(dp_{s+1}/dp_0) − √(dp_s/dp_0))² dp_0` and `Σ s D_s < ∞`. Then
`p s` converges in total variation to an invariant probability `π ≪ p 0`, `log (dp_s/dp_0)`
converges `π`-almost surely, and (1) holds with the constant `3·10⁶`.
-/

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Kol.HM

variable {α : Type*} [MeasurableSpace α]

section density
variable {ν : Measure α}

lemma real_withDensity {g : α → ℝ} (hg : Integrable g ν) (h0 : 0 ≤ᵐ[ν] g) {A : Set α}
    (hA : MeasurableSet A) :
    (ν.withDensity fun x => ENNReal.ofReal (g x)).real A = ∫ x in A, g x ∂ν := by
  rw [Measure.real, withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn
    (ae_restrict_of_ae h0), ENNReal.toReal_ofReal (setIntegral_nonneg_of_ae h0)]

lemma integrable_of_prob {g : α → ℝ} (hg : Measurable g) (h0 : ∀ x, 0 ≤ g x)
    [IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (g x))] : Integrable g ν := by
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0), ← setLIntegral_univ,
    ← withDensity_apply _ MeasurableSet.univ, measure_univ]
  exact ENNReal.one_lt_top

/-- Densities that are Cauchy in total variation converge in `L¹`. -/
theorem exists_L1_limit {p : ℕ → Measure α} [∀ s, IsProbabilityMeasure (p s)] {f : ℕ → α → ℝ}
    (hf : ∀ s, Measurable (f s)) (h0 : ∀ s x, 0 ≤ f s x)
    (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x))
    (hc : ∀ η > 0, ∃ n, ∀ m ≥ n, ∀ A, MeasurableSet A → |(p m).real A - (p n).real A| ≤ η) :
    ∃ F : α → ℝ, Measurable F ∧ Integrable F ν ∧ 0 ≤ᵐ[ν] F ∧
      Tendsto (fun n => ∫ x, |f n x - F x| ∂ν) atTop (𝓝 0) := by
  have hi : ∀ s, Integrable (f s) ν := fun s => by
    have : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (f s x)) :=
      hd s ▸ inferInstance
    exact integrable_of_prob (hf s) (h0 s)
  have hr : ∀ s A, MeasurableSet A → (p s).real A = ∫ x in A, f s x ∂ν := fun s A hA => by
    rw [hd s, real_withDensity (hi s) (ae_of_all _ (h0 s)) hA]
  have hL : CauchySeq fun n => (hi n).toL1 (f n) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := hc (ε / 3) (by positivity)
    refine ⟨n, fun m hm => ?_⟩
    rw [dist_eq_norm, ← Integrable.toL1_sub _ _ (hi m) (hi n), L1.norm_of_fun_eq_integral_norm,
      integral_norm_eq_pos_sub_neg ((hi m).sub (hi n))]
    have hg : Measurable (f m - f n) := (hf m).sub (hf n)
    have a1 := hn m hm {x | 0 ≤ (f m - f n) x} (measurableSet_le measurable_const hg)
    have a2 := hn m hm {x | (f m - f n) x ≤ 0} (measurableSet_le hg measurable_const)
    have e : ∀ A, ∫ x in A, (f m - f n) x ∂ν = ∫ x in A, f m x ∂ν - ∫ x in A, f n x ∂ν :=
      fun A => integral_sub (hi m).integrableOn (hi n).integrableOn
    rw [hr _ _ (measurableSet_le measurable_const hg),
      hr _ _ (measurableSet_le measurable_const hg), ← e] at a1
    rw [hr _ _ (measurableSet_le hg measurable_const),
      hr _ _ (measurableSet_le hg measurable_const), ← e] at a2
    rw [abs_le] at a1 a2
    linarith [a1.2, a2.1]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hL
  have iF : Integrable (F : α → ℝ) ν := L1.integrable_coeFn F
  have hF1 : Tendsto (fun n => ∫ x, |f n x - F x| ∂ν) atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.1 hF).congr fun n => ?_
    have : (hi n).toL1 (f n) - F = ((hi n).sub iF).toL1 (f n - (F : α → ℝ)) := by
      rw [Integrable.toL1_sub _ _ (hi n) iF, Integrable.toL1_coeFn]
    rw [this, L1.norm_of_fun_eq_integral_norm]
    rfl
  refine ⟨F, (Lp.stronglyMeasurable F).measurable, iF, ?_, hF1⟩
  refine ae_nonneg_of_forall_setIntegral_nonneg iF fun A hA _ => ?_
  refine ge_of_tendsto' (x := atTop) (b := 0) (f := fun n => ∫ x in A, f n x ∂ν) ?_
    fun n => integral_nonneg (h0 n)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hF1
  rw [← integral_sub (hi n).integrableOn iF.integrableOn]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral ((hi n).sub iF).norm (ae_of_all _ fun _ => norm_nonneg _))

/-- `p s → π` uniformly on measurable sets. -/
def TVLim (p : ℕ → Measure α) (π : Measure α) : Prop :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ A, MeasurableSet A → |(p s).real A - π.real A| ≤ ε

/-- A total variation limit of `p 0 P^s` exists and is invariant. -/
theorem exists_invariant_limit (P : Kernel α α) [IsMarkovKernel P] {p : ℕ → Measure α}
    [∀ s, IsProbabilityMeasure (p s)] (hp : ∀ s, p (s + 1) = (p s).bind P) {f : ℕ → α → ℝ}
    (hf : ∀ s, Measurable (f s)) (h0 : ∀ s x, 0 ≤ f s x)
    (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x))
    (hc : ∀ η > 0, ∃ n, ∀ m ≥ n, ∀ A, MeasurableSet A → |(p m).real A - (p n).real A| ≤ η) :
    ∃ π : Measure α, IsProbabilityMeasure π ∧ π ≪ ν ∧ P.Invariant π ∧ TVLim p π := by
  obtain ⟨F, mF, iF, F0, hF⟩ := exists_L1_limit hf h0 hd hc
  have hi : ∀ s, Integrable (f s) ν := fun s => by
    have : IsProbabilityMeasure (ν.withDensity fun x => ENNReal.ofReal (f s x)) :=
      hd s ▸ inferInstance
    exact integrable_of_prob (hf s) (h0 s)
  set π := ν.withDensity fun x => ENNReal.ofReal (F x) with hπ
  -- integrals of functions with values in `[0,1]`
  have key : ∀ φ : α → ℝ, Measurable φ → (∀ x, |φ x| ≤ 1) → ∀ n,
      |∫ x, φ x * f n x ∂ν - ∫ x, φ x * F x ∂ν| ≤ ∫ x, |f n x - F x| ∂ν := by
    intro φ hφ h1 n
    have i1 : ∀ {g : α → ℝ}, Integrable g ν → Integrable (fun x => φ x * g x) ν := fun hg =>
      hg.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ h1)
    rw [← integral_sub (i1 (hi n)) (i1 iF)]
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      ((i1 (hi n)).sub (i1 iF)).norm ((hi n).sub iF).norm fun x => ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h1 x)
  have ind : ∀ {A : Set α} (g : α → ℝ), MeasurableSet A →
      ∫ x in A, g x ∂ν = ∫ x, A.indicator (fun _ => (1 : ℝ)) x * g x ∂ν := fun {A} g hA => by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  have tv : ∀ n A, MeasurableSet A → |(p n).real A - π.real A| ≤ ∫ x, |f n x - F x| ∂ν := by
    intro n A hA
    rw [hd n, real_withDensity (hi n) (ae_of_all _ (h0 n)) hA, hπ, real_withDensity iF F0 hA,
      ind _ hA, ind _ hA]
    refine key _ (measurable_const.indicator hA) (fun x => ?_) n
    by_cases hx : x ∈ A <;> simp [hx]
  have lim : ∀ A, MeasurableSet A → Tendsto (fun n => (p n).real A) atTop (𝓝 (π.real A)) :=
    fun A hA => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => tv n A hA) hF)
  have fin : IsFiniteMeasure π := isFiniteMeasure_withDensity_ofReal iF.2
  have pr : IsProbabilityMeasure π := by
    have := tendsto_nhds_unique (lim _ MeasurableSet.univ) 
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n => (probReal_univ (μ := p n)).symm)
    exact ⟨by rw [← ENNReal.toReal_eq_one_iff]; exact this⟩
  refine ⟨π, pr, withDensity_absolutelyContinuous _ _, ?_, ?_⟩
  · have bindr : ∀ (μ : Measure α) [IsProbabilityMeasure μ] (A : Set α), MeasurableSet A →
        (μ.bind P).real A = ∫ x, (P x).real A ∂μ := by
      intro μ _ A hA
      rw [Measure.real, Measure.bind_apply hA P.aemeasurable]
      exact (integral_toReal (P.measurable_coe hA).aemeasurable
        (ae_of_all _ fun x => measure_lt_top _ _)).symm
    have dens : ∀ {g : α → ℝ}, Measurable g → 0 ≤ᵐ[ν] g → ∀ A,
        ∫ x, (P x).real A ∂(ν.withDensity fun x => ENNReal.ofReal (g x)) =
          ∫ x, (P x).real A * g x ∂ν := by
      intro g hg g0 A
      rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [g0] with x hx
      rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
    have : IsProbabilityMeasure (π.bind P) := inferInstance
    refine Measure.ext fun A hA => ?_
    refine (measureReal_eq_measureReal_iff).1 ?_
    refine tendsto_nhds_unique ?_ ((lim A hA).comp (tendsto_add_atTop_nat 1))
    rw [bindr π A hA, hπ, dens mF F0]
    have e : ∀ n, (p (n + 1)).real A = ∫ x, (P x).real A * f n x ∂ν := fun n => by
      rw [hp, bindr _ A hA]
      conv_lhs => rw [hd n]
      exact dens (hf n) (ae_of_all _ (h0 n)) A
    simp only [Function.comp_def, e]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => key _ (P.measurable_coe hA).ennreal_toReal (fun x => ?_) n) hF)
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one (μ := P x)
  · intro ε hε
    filter_upwards [hF.eventually_le_const hε] with n hn A hA
    exact (tv n A hA).trans hn

end density

section main
variable (P : Kernel α α) [IsMarkovKernel P] {ν : Measure α} {p : ℕ → Measure α} {f : ℕ → α → ℝ}

/-- `{x | ∃ j, ε < |log (f (n+j) x / f n x)|}`. -/
def Bad (f : ℕ → α → ℝ) (n : ℕ) (ε : ℝ) : Set α :=
  {x | ∃ j, ε < |Real.log (f (n + j) x / f n x)|}

lemma measurableSet_Bad (hf : ∀ s, Measurable (f s)) (n : ℕ) (ε : ℝ) :
    MeasurableSet (Bad f n ε) := by
  have : Bad f n ε = ⋃ j, {x | ε < |Real.log (f (n + j) x / f n x)|} := by ext; simp [Bad]
  rw [this]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const (((hf _).div (hf _)).log).abs

/-- Comparison of two of the laws on a set where the densities compare. -/
lemma real_le_of_density_le [∀ s, IsProbabilityMeasure (p s)]
    (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x)) {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {S : Set α} (hS : MeasurableSet S) (h : ∀ x ∈ S, f m x ≤ c * f n x) :
    (p m).real S ≤ c * (p n).real S := by
  have : p m S ≤ ENNReal.ofReal c * p n S := by
    rw [hd m, hd n, withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hS fun x hx => ?_
    rw [← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h x hx)
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h2

/-- **§2.5.** The good set of (1) gives closeness in total variation. -/
lemma tv_of_bad [∀ s, IsProbabilityMeasure (p s)] (hf : ∀ s, Measurable (f s))
    (h0 : ∀ s x, 0 < f s x) (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x))
    {n : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hB : (p n).real (Bad f n ε) ≤ δ) (j : ℕ)
    {A : Set α} (hA : MeasurableSet A) : |(p (n + j)).real A - (p n).real A| ≤ 4 * ε + δ := by
  have mB := measurableSet_Bad hf n ε
  have ex := abs_le.1 (Real.abs_exp_sub_one_le (x := ε) (by rw [abs_of_pos hε]; linarith))
  rw [abs_of_pos hε] at ex
  have ge : ∀ x ∈ (Bad f n ε)ᶜ, |Real.log (f (n + j) x / f n x)| ≤ ε := fun x hx => by
    by_contra hc; exact hx ⟨j, not_le.1 hc⟩
  have up : ∀ x ∈ (Bad f n ε)ᶜ, f (n + j) x ≤ Real.exp ε * f n x := fun x hx => by
    have := (abs_le.1 (ge x hx)).2
    rwa [Real.log_le_iff_le_exp (div_pos (h0 _ _) (h0 _ _)), div_le_iff₀ (h0 _ _)] at this
  have dn : ∀ x ∈ (Bad f n ε)ᶜ, f n x ≤ Real.exp ε * f (n + j) x := fun x hx => by
    have := (abs_le.1 (ge x hx)).1
    rw [Real.le_log_iff_exp_le (div_pos (h0 _ _) (h0 _ _)), le_div_iff₀ (h0 _ _), Real.exp_neg,
      inv_mul_le_iff₀ (Real.exp_pos _)] at this
    exact this
  have g1 := real_le_of_density_le hd (Real.exp_pos ε).le mB.compl dn
  have g2 := probReal_compl_eq_one_sub (μ := p n) mB
  have g3 := probReal_compl_eq_one_sub (μ := p (n + j)) mB
  have q1 : (p (n + j)).real (Bad f n ε)ᶜ ≤ 1 := measureReal_le_one
  have q0 : 0 ≤ (p (n + j)).real (Bad f n ε)ᶜ := measureReal_nonneg
  have one : ∀ {S : Set α}, MeasurableSet S → (p (n + j)).real S ≤ (p n).real S + 4 * ε + δ := by
    intro S hS
    have a1 := measureReal_inter_add_sdiff (μ := p (n + j)) (s := S) mB
    have a2 : (p (n + j)).real (S ∩ Bad f n ε) ≤ (p (n + j)).real (Bad f n ε) :=
      measureReal_mono Set.inter_subset_right
    have a3 := real_le_of_density_le hd (Real.exp_pos ε).le (hS.diff mB)
      (fun x hx => up x hx.2)
    have a4 : (p n).real (S \ Bad f n ε) ≤ (p n).real S := measureReal_mono Set.sdiff_subset
    have a5 : 0 ≤ (p n).real (S \ Bad f n ε) := measureReal_nonneg
    have a6 : (p n).real (S \ Bad f n ε) ≤ 1 := measureReal_le_one
    nlinarith
  have o1 := one hA
  have o2 := one hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at o2
  rw [abs_le]; constructor <;> linarith

/-- Laws whose bad sets have small mass for each `ε` are uniformly Cauchy in total variation. -/
lemma cauchy_of_bad [∀ s, IsProbabilityMeasure (p s)] (hf : ∀ s, Measurable (f s))
    (h0 : ∀ s x, 0 < f s x) (hd : ∀ s, p s = ν.withDensity fun x => ENNReal.ofReal (f s x))
    (hB : ∀ ε, 0 < ε → ε ≤ 1 / 2 → Tendsto (fun n => (p n).real (Bad f n ε)) atTop (𝓝 0)) :
    ∀ η > 0, ∃ n, ∀ m ≥ n, ∀ A, MeasurableSet A → |(p m).real A - (p n).real A| ≤ η := by
  intro η hη
  set ε := min (1 / 2) (η / 8) with hε
  have e0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have e1 : ε ≤ η / 8 := min_le_right _ _
  obtain ⟨n, hn⟩ := ((hB ε e0 (min_le_left _ _)).eventually_le_const
    (show (0 : ℝ) < η / 2 by linarith)).exists
  refine ⟨n, fun m hm A hA => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (tv_of_bad hf h0 hd e0 (min_le_left _ _) hn j hA).trans (by linarith)

/-- **Almost sure convergence** of `log f_n` under the limit. -/
lemma ae_tendsto_log {π : Measure α} [IsProbabilityMeasure π] (hπ : TVLim p π)
    (hf : ∀ s, Measurable (f s)) (h0 : ∀ s x, 0 < f s x)
    (hB : ∀ ε, 0 < ε → ε ≤ 1 / 2 → Tendsto (fun n => (p n).real (Bad f n ε)) atTop (𝓝 0)) :
    ∀ᵐ x ∂π, ∃ l, Tendsto (fun n => Real.log (f n x)) atTop (𝓝 l) := by
  have hk : ∀ k : ℕ, ∀ᵐ x ∂π, ∃ n, x ∉ Bad f n (1 / ((k : ℝ) + 2)) := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 2)
    have e0 : 0 < ε := by positivity
    have e1 : ε ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [k.cast_nonneg (α := ℝ)])
    rw [ae_iff]
    have : {x | ¬ ∃ n, x ∉ Bad f n ε} = ⋂ n, Bad f n ε := by ext; simp
    rw [this, ← measureReal_eq_zero_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) measureReal_nonneg
    obtain ⟨n, h1, h2⟩ := ((hπ (η / 2) (half_pos hη)).and
      ((hB ε e0 e1).eventually_le_const (half_pos hη))).exists
    have h3 := (abs_le.1 (h1 _ (measurableSet_Bad hf n ε))).1
    have h4 : π.real (⋂ n, Bad f n ε) ≤ π.real (Bad f n ε) :=
      measureReal_mono (Set.iInter_subset _ n)
    linarith
  filter_upwards [ae_all_iff.2 hk] with x hx
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := hx k
  refine ⟨n, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h1 : |Real.log (f (n + j) x / f n x)| ≤ 1 / ((k : ℝ) + 2) := by
    by_contra hc; exact hn ⟨j, not_le.1 hc⟩
  rw [Real.log_div (h0 _ _).ne' (h0 _ _).ne'] at h1
  rw [Real.dist_eq]
  have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- The density `dp_s/dp_0`, as a real function. -/
noncomputable def dens (p : ℕ → Measure α) (s : ℕ) (x : α) : ℝ := ((p s).rnDeriv (p 0) x).toReal

/-- The squared Hellinger increments `D_s = ∫ (√(dp_{s+1}/dp_0) − √(dp_s/dp_0))² dp_0`. -/
noncomputable def HD (p : ℕ → Measure α) (s : ℕ) : ℝ :=
  ∫ x, (√(dens p (s + 1) x) - √(dens p s x)) ^ 2 ∂(p 0)

/-- **Theorem (hellinger-markov).** `p s = p 0 P^s`, all equivalent to `p 0`, `Σ s D_s < ∞`.
1. For `n ≥ 1`, `0 < ε ≤ 1/2`:
   `p_n {x : sup_j |log (p_{n+j}(x)/p_n(x))| > ε} ≤ 3·10⁶ ε⁻² E_n`,
   `E_n = Σ_{r ≥ max(1,⌊n/2⌋)} r D_r`.
2. `p s` converges in total variation to an invariant probability `π ≪ p 0`.
3. `log (dp_s/dp_0)` converges to a finite limit `π`-almost surely. -/
theorem hellinger_markov [IsProbabilityMeasure (p 0)] (hp : ∀ s, p (s + 1) = (p s).bind P)
    (hac : ∀ s, p s ≪ p 0) (hac' : ∀ s, p 0 ≪ p s)
    (hs : Summable fun r : ℕ => (r : ℝ) * HD p r) :
    (∀ n, 1 ≤ n → ∀ ε, 0 < ε → ε ≤ 1 / 2 →
      (p n).real {x | ∃ j, ε < |Real.log (dens p (n + j) x / dens p n x)|} ≤
        3000000 / ε ^ 2 * En (HD p) n) ∧
    ∃ π : Measure α, IsProbabilityMeasure π ∧ π ≪ p 0 ∧ P.Invariant π ∧ TVLim p π ∧
      ∀ᵐ x ∂π, ∃ l, Tendsto (fun n => Real.log (dens p n x)) atTop (𝓝 l) := by
  classical
  have pr : ∀ s, IsProbabilityMeasure (p s) := fun s => by
    induction s with
    | zero => infer_instance
    | succ s ih => rw [hp]; infer_instance
  -- positive measurable versions of the densities
  set g : ℕ → α → ℝ := fun s x => if 0 < dens p s x then dens p s x else 1 with hg
  have md : ∀ s, Measurable (dens p s) := fun s => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have mg : ∀ s, Measurable (g s) := fun s =>
    Measurable.ite (measurableSet_lt measurable_const (md s)) (md s) measurable_const
  have g0 : ∀ s x, 0 < g s x := fun s x => by
    simp only [hg]; split_ifs with h
    exacts [h, one_pos]
  have ge : ∀ᵐ x ∂(p 0), ∀ s, g s x = dens p s x := by
    refine ae_all_iff.2 fun s => ?_
    filter_upwards [Measure.rnDeriv_pos' (hac' s), Measure.rnDeriv_lt_top (p s) (p 0)] with x h1 h2
    exact ite_eq_left (ENNReal.toReal_pos h1.ne' h2.ne)
  have hd : ∀ s, p s = (p 0).withDensity fun x => ENNReal.ofReal (g s x) := fun s => by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ (hac s)]
    refine withDensity_congr_ae ?_
    filter_upwards [ge, Measure.rnDeriv_lt_top (p s) (p 0)] with x h1 h2
    rw [h1 s, dens, ENNReal.ofReal_toReal h2.ne]
  have hD : DD (p 0) g = HD p := by
    ext s
    refine integral_congr_ae ?_
    filter_upwards [ge] with x h1
    rw [h1, h1]
  have hs' : Summable fun r : ℕ => (r : ℝ) * DD (p 0) g r := by rwa [hD]
  have max := fun {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (h1 : 0 < ε) (h2 : ε ≤ 1 / 2) =>
    maximal_pos P hp mg g0 hd hs' hn h1 h2
  rw [hD] at max
  have hB : ∀ ε, 0 < ε → ε ≤ 1 / 2 →
      Tendsto (fun n => (p n).real (Bad g n ε)) atTop (𝓝 0) := by
    intro ε h1 h2
    have h3 := (tendsto_En (D := HD p) hs).const_mul (3000000 / ε ^ 2)
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h3
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact max hn h1 h2
  refine ⟨fun n hn ε h1 h2 => ?_, ?_⟩
  · refine le_trans (le_of_eq (measureReal_congr ?_)) (max hn h1 h2)
    filter_upwards [(hac n).ae_le ge] with x hx
    simp only [hx]
  · obtain ⟨π, h1, h2, h3, h4⟩ := exists_invariant_limit P hp mg (fun s x => (g0 s x).le) hd
      (cauchy_of_bad mg g0 hd hB)
    refine ⟨π, h1, h2, h3, h4, ?_⟩
    filter_upwards [ae_tendsto_log h4 mg g0 hB, h2.ae_le ge] with x hx hx2
    simpa only [hx2] using hx

end main

end Kol.HM
