import AerEnt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Martingale.Convergence

/-! Theorem 3(b) of `results/measures/almost-every-row`. -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open scoped ENNReal

variable {n m k : ℕ}

lemma meas_ray {Ω : Type*} {s : MeasurableSpace Ω} {f : Ω → R} (h : ∀ i, Measurable fun x => f x i) :
    Measurable f := measurable_pi_iff.2 h

/-- `β₁ … β_k` and `τ₂ … τ_k`. -/
def gk (k : ℕ) (p : R × R) : (Fin k → Bool) × (Fin (k - 1) → Bool) :=
  (fun i => p.1 i, fun i => p.2 (i + 1))

lemma measurable_gk (k : ℕ) : Measurable (gk k) :=
  (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_snd)

/-- The σ-algebra of `β₁ … β_k, τ₂ … τ_k`. -/
@[instance_reducible] def Sk (k : ℕ) : MeasurableSpace (R × R) := MeasurableSpace.comap (gk k) inferInstance

lemma Sk_le (k : ℕ) : Sk k ≤ Prod.instMeasurableSpace := (measurable_gk k).comap_le

lemma Sk_mono : Monotone Sk := fun a b h => by
  refine measurable_iff_comap_le.1 ?_
  have : gk a = (fun q : (Fin b → Bool) × (Fin (b - 1) → Bool) =>
      ((fun i : Fin a => q.1 ⟨i, by omega⟩, fun i : Fin (a - 1) => q.2 ⟨i, by omega⟩) :
        (Fin a → Bool) × (Fin (a - 1) → Bool))) ∘ gk b := rfl
  rw [this]
  exact (measurable_of_countable _).comp (comap_measurable (gk b))

/-- The filtration of the finite parts. -/
def Fk : Filtration ℕ (Prod.instMeasurableSpace : MeasurableSpace (R × R)) := ⟨Sk, Sk_mono, Sk_le⟩

lemma iSup_Sk : ⨆ k, Sk k = Sr := by
  refine le_antisymm (iSup_le fun k => ?_) ?_
  · refine measurable_iff_comap_le.1 ?_
    have : gk k = (fun q : R × R => ((fun i : Fin k => q.1 i, fun i : Fin (k - 1) => q.2 i) :
        (Fin k → Bool) × (Fin (k - 1) → Bool))) ∘ rest := rfl
    rw [this]
    refine Measurable.comp ?_ (comap_measurable rest)
    exact (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_fst).prodMk
      (measurable_pi_iff.2 fun _ => (measurable_pi_apply _).comp measurable_snd)
  · refine measurable_iff_comap_le.1 ?_
    have a (i : ℕ) : Measurable[⨆ k, Sk k] fun p : R × R => p.1 i := by
      refine Measurable.mono ?_ (le_iSup Sk (i + 1)) le_rfl
      have : (fun p : R × R => p.1 i) = (fun q : (Fin (i + 1) → Bool) × (Fin (i + 1 - 1) → Bool) =>
        q.1 ⟨i, by omega⟩) ∘ gk (i + 1) := rfl
      rw [this]
      exact (measurable_of_countable _).comp (comap_measurable (gk (i + 1)))
    have b (i : ℕ) : Measurable[⨆ k, Sk k] fun p : R × R => p.2 (i + 1) := by
      refine Measurable.mono ?_ (le_iSup Sk (i + 2)) le_rfl
      have : (fun p : R × R => p.2 (i + 1)) = (fun q : (Fin (i + 2) → Bool) × (Fin (i + 2 - 1) → Bool) =>
        q.2 ⟨i, by omega⟩) ∘ gk (i + 2) := rfl
      rw [this]
      exact (measurable_of_countable _).comp (comap_measurable (gk (i + 2)))
    exact Measurable.prodMk (meas_ray a) (meas_ray b)

/-- Knowing more does not increase the entropy. -/
lemma Hb_anti (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] {A : Set (R × R)} (hA : MeasurableSet A)
    {s t : MeasurableSpace (R × R)} (hst : s ≤ t) (ht : t ≤ Prod.instMeasurableSpace) :
    Hb Λ t A ≤ Hb Λ s A := by
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have j := Real.strictConcave_binEntropy.concaveOn.condExp_map_le (μ := Λ) (hst.trans ht)
    (f := Λ[A.indicator (fun _ => (1 : ℝ)) | t])
    Real.binEntropy_continuous.continuousOn.upperSemicontinuousOn (theta_mem Λ hA t) isClosed_Icc
    integrable_condExp (int_ent Λ hA t)
  rw [← integral_condExp (hst.trans ht)]
  refine integral_mono_ae integrable_condExp (int_ent Λ hA s) ?_
  filter_upwards [j, condExp_condExp_of_le (μ := Λ) (f := A.indicator (fun _ => (1 : ℝ))) hst ht]
    with p a b
  refine a.trans (le_of_eq ?_)
  rw [Function.comp_apply, b]

/-- The entropy given `β₁ … β_k, τ₂ … τ_k` as a finite sum. -/
lemma Hb_fin (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] (k : ℕ) :
    Hb Λ (Sk k) T1 = (∑ a, (Real.negMulLog (Λ.real (T1 ∩ gk k ⁻¹' {a})) +
      Real.negMulLog (Λ.real (gk k ⁻¹' {a}) - Λ.real (T1 ∩ gk k ⁻¹' {a})) -
      Real.negMulLog (Λ.real (gk k ⁻¹' {a})))) / Real.log 2 := by
  rw [Hb]; congr 1
  obtain ⟨F, -, hF⟩ := (stronglyMeasurable_condExp (m := Sk k) (μ := Λ)
    (f := T1.indicator fun _ => (1 : ℝ))).exists_eq_measurable_comp
  have mm : IsProbabilityMeasure (Λ.map (gk k)) :=
    ⟨by rw [Measure.map_apply (measurable_gk k) .univ, Set.preimage_univ, measure_univ]⟩
  have q (a) : (Λ.map (gk k)).real {a} = Λ.real (gk k ⁻¹' {a}) := by
    rw [measureReal_def, Measure.map_apply (measurable_gk k) (measurableSet_singleton a)]; rfl
  have e (a) : Λ.real (gk k ⁻¹' {a}) * F a = Λ.real (T1 ∩ gk k ⁻¹' {a}) := by
    have i1 : Integrable (T1.indicator fun _ => (1 : ℝ)) Λ := (integrable_const 1).indicator meas_T1
    have := setIntegral_condExp (Sk_le k) i1 (s := gk k ⁻¹' {a}) ⟨{a}, measurableSet_singleton a, rfl⟩
    rw [hF, integral_indicator_const _ meas_T1, smul_eq_mul, mul_one,
      measureReal_restrict_apply meas_T1] at this
    rw [← this, setIntegral_congr_fun (g := fun _ => F a)
      (measurable_gk k (measurableSet_singleton a)) (fun p (hp : gk k p = a) => by
        rw [Function.comp_apply, hp]), setIntegral_const, smul_eq_mul]
  rw [hF]
  change ∫ p, (fun a => Real.binEntropy (F a)) (gk k p) ∂Λ = _
  refine (integral_map (f := fun a => Real.binEntropy (F a)) (measurable_gk k).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable).symm.trans ?_
  rw [integral_countable .of_finite, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [q, ← e a, smul_eq_mul]
  generalize Λ.real (gk k ⁻¹' {a}) = x
  rw [show x - x * F a = x * (1 - F a) by ring, Real.negMulLog_mul, Real.negMulLog_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

lemma clopen_gk (k : ℕ) (a) : IsClopen (gk k ⁻¹' {a}) :=
  (isClopen_discrete _).preimage ((continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
    (continuous_pi fun _ => (continuous_apply _).comp continuous_snd))

lemma clopen_T1 : IsClopen T1 :=
  (isClopen_discrete {true}).preimage ((continuous_apply 0).comp continuous_snd)

/-- The entropy given finitely many letters is continuous in the law. -/
lemma Hb_cont {M : ℕ → ProbabilityMeasure (R × R)} {Λ : ProbabilityMeasure (R × R)}
    (h : Tendsto M atTop (𝓝 Λ)) (k : ℕ) :
    Tendsto (fun j => Hb (M j : Measure (R × R)) (Sk k) T1) atTop
      (𝓝 (Hb (Λ : Measure (R × R)) (Sk k) T1)) := by
  simp only [Hb_fin]
  refine (tendsto_finsetSum _ fun a _ => ?_).div_const _
  have q := tendsto_clopen h (clopen_gk k a)
  have p := tendsto_clopen h (clopen_T1.inter (clopen_gk k a))
  have c := Real.continuous_negMulLog
  exact (((c.tendsto _).comp p).add ((c.tendsto _).comp (q.sub p))).sub ((c.tendsto _).comp q)

/-- The entropies given finitely many letters tend to the entropy given all of them. -/
lemma Hb_lim (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] :
    Tendsto (fun k => Hb Λ (Sk k) T1) atTop (𝓝 (Hrest Λ)) := by
  refine Tendsto.div_const ?_ _
  have t := tendsto_ae_condExp (μ := Λ) (ℱ := Fk) (T1.indicator fun _ => (1 : ℝ))
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.log 2)
    (fun k => (int_ent Λ meas_T1 (Sk k)).1) (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [theta_mem Λ meas_T1 (Sk k)] with p hp
    rw [Real.norm_of_nonneg (Real.binEntropy_nonneg hp.1 hp.2)]
    exact Real.binEntropy_le_log_two
  · rw [show (⨆ k, Fk k) = Sr from iSup_Sk] at t
    filter_upwards [t] with p hp using (Real.binEntropy_continuous.tendsto _).comp hp

/-- **Theorem 3(b).** If for a `c > 2/5` and every `k` the entropy of `τ₁^{(n)}` given
`β₁ … β_k, τ₂^{(n)} … τ_k^{(n)}` is at least `c` for infinitely many `n`, there is a limit law as in
Theorem 3(a). -/
theorem three_b {c : ℝ} (hc : 2 / 5 < c)
    (h : ∀ k, ∃ᶠ n in atTop, c ≤ Hb (Jn n : Measure (R × R)) (Sk k) T1) :
    ∃ Λ, IsLim Λ ∧ 2 / 5 < Hrest (Λ : Measure (R × R)) := by
  obtain ⟨φ, h1, h2⟩ := extraction_forall_of_frequently h
  obtain ⟨Λ, ψ, h3, h4⟩ := CompactSpace.tendsto_subseq fun j => Jn (φ j)
  refine ⟨Λ, ⟨φ ∘ ψ, h1.comp h3, h4⟩, hc.trans_le ?_⟩
  refine ge_of_tendsto' (Hb_lim _) fun k => ge_of_tendsto (Hb_cont h4 k) ?_
  filter_upwards [eventually_ge_atTop k] with j hj
  exact (h2 (ψ j)).trans (Hb_anti _ meas_T1 (Sk_mono (hj.trans (h3.id_le j))) (Sk_le _))

/-- Theorem 3(b) together with (a). -/
theorem three_ab {c : ℝ} (hc : 2 / 5 < c)
    (h : ∀ k, ∃ᶠ n in atTop, c ≤ Hb (Jn n : Measure (R × R)) (Sk k) T1) : ∀ᵐ β ∂fm, Fu (Phi β) := by
  obtain ⟨Λ, a, b⟩ := three_b hc h
  exact three_a (.inl a) b

end Kol.Aer
