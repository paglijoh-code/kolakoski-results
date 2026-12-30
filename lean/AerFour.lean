import AerCr

/-! Theorem 4 of `results/measures/almost-every-row`. -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open scoped ENNReal

variable {β γ : R} {n m : ℕ}

/-- `(β, Aβ, A²β, B²β)`. -/
def qd (n : ℕ) (β : R) : (R × R) × (R × R) :=
  ((β, cr false n β), (cr false n (cr false n β), cr true n (cr true n β)))

lemma cr_out (a : Bool) (n : ℕ) : ∀ β {i}, n ≤ i → cr a n β i = β i := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    intro β i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hi)
    exact ih (tl β) (by omega)

lemma measurable_cr (a : Bool) (n : ℕ) : Measurable (cr a n) := by
  refine meas_ray fun i => measurable_to_bool (meas_of_agr (n + i + 1) fun {β γ} h => ?_)
  rw [Set.mem_preimage, Set.mem_preimage]
  by_cases hi : i < n
  · rw [cr_congr a n (h.mono (by omega)) i hi]
  · rw [cr_out a n β (by omega), cr_out a n γ (by omega), h i (by omega)]

lemma measurable_qd (n : ℕ) : Measurable (qd n) := by
  have a := measurable_cr false n
  have b := measurable_cr true n
  exact (measurable_id.prodMk a).prodMk ((a.comp a).prodMk (b.comp b))

/-- The law of `(β, Aβ, A²β, B²β)`. -/
noncomputable def Kq (n : ℕ) : ProbabilityMeasure ((R × R) × (R × R)) :=
  ⟨fm.map (qd n), ⟨by rw [Measure.map_apply (measurable_qd n) .univ, Set.preimage_univ, measure_univ]⟩⟩

/-- The averages of these laws. -/
noncomputable def Wq (N : ℕ) : ProbabilityMeasure ((R × R) × (R × R)) :=
  ⟨((N : ℝ≥0∞) + 1)⁻¹ • ∑ n ∈ Finset.range (N + 1), (Kq n : Measure _), ⟨by
    rw [smul_apply, sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      smul_eq_mul]
    rw [Nat.cast_succ, ENNReal.inv_mul_cancel (by simp) (by finiteness)]⟩⟩

lemma Wq_real (N : ℕ) {A : Set ((R × R) × (R × R))} (hA : MeasurableSet A) :
    (Wq N : Measure _).real A = av (fun n => fm.real {β | qd n β ∈ A}) N := by
  have this (n : ℕ) : fm.real {β | qd n β ∈ A} = (Kq n : Measure _).real A := by
    rw [measureReal_def, measureReal_def, Kq, ProbabilityMeasure.coe_mk,
      Measure.map_apply (measurable_qd n) hA]; rfl
  simp only [this]
  rw [av, measureReal_def, Wq, ProbabilityMeasure.coe_mk, smul_apply, sum_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_sum (by finiteness), ENNReal.toReal_inv]
  congr 2
  norm_cast

instance : TopologicalSpace.PseudoMetrizableSpace (ProbabilityMeasure ((R × R) × (R × R))) := by
  have : BorelSpace ((R × R) × (R × R)) := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace ((R × R) × (R × R)) := inferInstance
  have : TopologicalSpace.SeparableSpace ((R × R) × (R × R)) := inferInstance
  infer_instance

instance : CompactSpace (ProbabilityMeasure ((R × R) × (R × R))) := by
  have : BorelSpace ((R × R) × (R × R)) := inferInstance
  have : CompactSpace ((R × R) × (R × R)) := inferInstance
  have : T2Space ((R × R) × (R × R)) := inferInstance
  infer_instance

lemma xo_xo (β τ : R) : xo β (xo β τ) = τ := by
  funext i; exact (Bool.xor_assoc _ _ _).symm.trans (by rw [Bool.xor_self, Bool.false_xor])

lemma xo_cr (n : ℕ) (β : R) : xo β (cr false n β) = ta n β := by rw [cr_false, fl, xo_xo]

lemma cont_a : Continuous fun p : (R × R) × (R × R) => (p.1.1, xo p.1.1 p.1.2) :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_xo.comp continuous_fst)

lemma cont_b : Continuous fun p : (R × R) × (R × R) => (p.1.2, xo p.1.2 p.2.1) :=
  (continuous_snd.comp continuous_fst).prodMk (continuous_xo.comp
    ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))

lemma cont_c : Continuous fun p : (R × R) × (R × R) => (p.1.1, p.2.1) :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)

lemma cont_d : Continuous fun p : (R × R) × (R × R) => (p.1.1, p.2.2) :=
  (continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)

lemma cl_lim {φ : ℕ → ℕ} {Θ : ProbabilityMeasure ((R × R) × (R × R))}
    (h : Tendsto (fun j => Wq (φ j)) atTop (𝓝 Θ)) {A : Set ((R × R) × (R × R))} (hA : IsClopen A) :
    Tendsto (fun j => av (fun n => fm.real {β | qd n β ∈ A}) (φ j)) atTop
      (𝓝 ((Θ : Measure ((R × R) × (R × R))).real A)) :=
  ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (by
      rw [hA.frontier_eq, measure_empty]))).congr fun j => Wq_real _ hA.isClosed.measurableSet

lemma pair_law {φ : ℕ → ℕ} {Θ : ProbabilityMeasure ((R × R) × (R × R))} {Λ : ProbabilityMeasure (R × R)}
    (h : Tendsto (fun j => Wq (φ j)) atTop (𝓝 Θ)) (h2 : Tendsto (fun j => Vn' (φ j)) atTop (𝓝 Λ))
    {f : (R × R) × (R × R) → R × R} (hf : Continuous f)
    (k : ∀ n D, MeasurableSet D → fm.real {β | f (qd n β) ∈ D} = (Jn n : Measure (R × R)).real D) :
    (Θ : Measure ((R × R) × (R × R))).map f = Λ := by
  have : IsProbabilityMeasure ((Θ : Measure ((R × R) × (R × R))).map f) :=
    ⟨by rw [Measure.map_apply hf.measurable .univ, Set.preimage_univ, measure_univ]⟩
  refine ext_fd fun m D hD => ?_
  have mD := hD.clopen.isClosed.measurableSet
  rw [measureReal_def, Measure.map_apply hf.measurable mD]
  refine tendsto_nhds_unique (cl_lim h (hD.clopen.preimage hf)) ?_
  refine (tendsto_clopen h2 hD.clopen).congr fun j => ?_
  rw [Vn_real]
  exact congrArg (fun g => av g (φ j)) (funext fun n => (k n D mD).symm)

/-- Formula (2) for a joint limit law. -/
lemma sum_law {φ : ℕ → ℕ} {Θ : ProbabilityMeasure ((R × R) × (R × R))} (hφ : StrictMono φ)
    (h : Tendsto (fun j => Wq (φ j)) atTop (𝓝 Θ)) :
    (Θ : Measure ((R × R) × (R × R))).map (fun p => (p.1.1, p.2.1)) +
      (Θ : Measure ((R × R) × (R × R))).map (fun p => (p.1.1, p.2.2)) =
      (Θ : Measure ((R × R) × (R × R))).map Prod.fst +
        (Θ : Measure ((R × R) × (R × R))).map Prod.fst := by
  refine ext_fd fun m D hD => ?_
  have mD := hD.clopen.isClosed.measurableSet
  have e {f : (R × R) × (R × R) → R × R} (hf : Continuous f) :
      ((Θ : Measure ((R × R) × (R × R))).map f).real D =
        (Θ : Measure ((R × R) × (R × R))).real (f ⁻¹' D) := by
    rw [measureReal_def, Measure.map_apply hf.measurable mD]; rfl
  rw [measureReal_add_apply, measureReal_add_apply, e cont_c, e cont_d, e continuous_fst, ← two_mul]
  have a := cl_lim h (hD.clopen.preimage cont_c)
  have b := cl_lim h (hD.clopen.preimage cont_d)
  have c := cl_lim h (hD.clopen.preimage continuous_fst)
  exact tendsto_nhds_unique (a.add b) (two_lim hD hφ c)

/-- The joint limit law of `β`, `Aβ`, `A²β`, `B²β`. -/
lemma joint {Λ : ProbabilityMeasure (R × R)} (h : IsAvg Λ) :
    ∃ Θ : Measure ((R × R) × (R × R)), Θ.map (fun p => (p.1.1, xo p.1.1 p.1.2)) = Λ ∧
      Θ.map (fun p => (p.1.2, xo p.1.2 p.2.1)) = Λ ∧
      Θ.map (fun p => (p.1.1, p.2.1)) + Θ.map (fun p => (p.1.1, p.2.2)) =
        Θ.map Prod.fst + Θ.map Prod.fst := by
  obtain ⟨φ, h1, h2⟩ := h
  obtain ⟨Θ, ψ, h3, h4⟩ := CompactSpace.tendsto_subseq fun j => Wq (φ j)
  have h4 : Tendsto (fun j => Wq ((φ ∘ ψ) j)) atTop (𝓝 Θ) := h4
  have h5 : Tendsto (fun j => Vn' ((φ ∘ ψ) j)) atTop (𝓝 Λ) := h2.comp h3.tendsto_atTop
  refine ⟨Θ, pair_law h4 h5 cont_a fun n D mD => ?_, pair_law h4 h5 cont_b fun n D mD => ?_,
    sum_law (h1.comp h3) h4⟩
  · rw [Jn_real n mD]; simp only [qd, xo_cr]
  · rw [Jn_real n mD]; simp only [qd, xo_cr]
    simp only [cr_false]
    exact congrArg ENNReal.toReal (fm_fl n (measurable_pair n mD))

/-- **Theorem 4(a).** If the flips are a function of the colours under an averaged limit law, then
there are no flips. -/
theorem four_a {Λ : ProbabilityMeasure (R × R)} (h : IsAvg Λ) {T : R → R} (hT : Measurable T)
    (e : ∀ᵐ p ∂(Λ : Measure (R × R)), p.2 = T p.1) :
    ∀ᵐ p ∂(Λ : Measure (R × R)), p.2 = fun _ => false := by
  obtain ⟨Θ, l1, l2, s⟩ := joint h
  have a1 : ∀ᵐ p ∂Θ, xo p.1.1 p.1.2 = T p.1.1 :=
    ae_of_ae_map cont_a.measurable.aemeasurable (p := fun q : R × R => q.2 = T q.1) (l1 ▸ e)
  have a3 : ∀ᵐ p ∂Θ, xo p.1.1 p.2.1 = T p.1.1 := by
    have mB : MeasurableSet {q : R × R | xo q.1 q.2 = T q.1}ᶜ :=
      (measurableSet_eq_fun continuous_xo.measurable (hT.comp measurable_fst)).compl
    have z : Θ.map Prod.fst {q : R × R | xo q.1 q.2 = T q.1}ᶜ = 0 := by
      rw [Measure.map_apply measurable_fst mB]; exact a1
    have := congrArg (fun μ : Measure (R × R) => μ {q : R × R | xo q.1 q.2 = T q.1}ᶜ) s
    simp only [add_apply, z, add_zero, add_eq_zero] at this
    have := this.1
    rwa [Measure.map_apply cont_c.measurable mB] at this
  rw [← l2]
  refine (ae_map_iff cont_b.measurable.aemeasurable
    (measurableSet_eq_fun measurable_snd measurable_const)).2 ?_
  filter_upwards [a1, a3] with p a b
  have : p.1.2 = p.2.1 := by rw [← xo_xo p.1.1 p.1.2, a, ← b, xo_xo]
  rw [← this]
  exact funext fun i => Bool.xor_self _

/-- The σ-algebra of the colours. -/
@[instance_reducible] def Sc : MeasurableSpace (R × R) := MeasurableSpace.comap Prod.fst inferInstance

lemma Sc_le : Sc ≤ (Prod.instMeasurableSpace : MeasurableSpace (R × R)) := measurable_fst.comap_le

/-- `H_Λ(τ₁ | β)` in bits. -/
noncomputable def Hcol (Λ : Measure (R × R)) : ℝ := Hb Λ Sc T1

lemma Hcol_nonneg (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] : 0 ≤ Hcol Λ := by
  refine div_nonneg (integral_nonneg_of_ae ?_) (Real.log_pos one_lt_two).le
  filter_upwards [theta_mem Λ meas_T1 Sc] with p hp using Real.binEntropy_nonneg hp.1 hp.2

/-- If the entropy vanishes, `τ₁` is a function of the colours. -/
lemma Hcol_zero (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] (h : Hcol Λ = 0) :
    ∃ t : R → Bool, Measurable t ∧ ∀ᵐ p ∂Λ, p.2 0 = t p.1 := by
  have h := (div_eq_zero_iff.1 h).resolve_right (Real.log_pos one_lt_two).ne'
  rw [integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [theta_mem Λ meas_T1 Sc] with p hp using Real.binEntropy_nonneg hp.1 hp.2)
    (int_ent Λ meas_T1 Sc)] at h
  obtain ⟨F, mF, hF⟩ := (stronglyMeasurable_condExp (m := Sc) (μ := Λ)
    (f := T1.indicator fun _ => (1 : ℝ))).exists_eq_measurable_comp
  have i1 : Integrable (T1.indicator fun _ => (1 : ℝ)) Λ := (integrable_const 1).indicator meas_T1
  have mB (x : ℝ) : MeasurableSet {β | F β = x} := mF.measurable (measurableSet_singleton x)
  have e (x : ℝ) : Λ.real (T1 ∩ Prod.fst ⁻¹' {β | F β = x}) = x * Λ.real (Prod.fst ⁻¹' {β | F β = x}) := by
    have := setIntegral_condExp Sc_le i1 (s := Prod.fst ⁻¹' {β | F β = x}) ⟨_, mB x, rfl⟩
    rw [hF, integral_indicator_const _ meas_T1, smul_eq_mul, mul_one,
      measureReal_restrict_apply meas_T1] at this
    refine this.symm.trans ?_
    rw [setIntegral_congr_fun (f := F ∘ Prod.fst) (g := fun _ => x) (measurable_fst (mB x))
      (fun p (hp : F p.1 = x) => hp), setIntegral_const, smul_eq_mul, mul_comm]
  have z0 : Λ (T1 ∩ Prod.fst ⁻¹' {β | F β = 0}) = 0 :=
    (measureReal_eq_zero_iff (by finiteness)).1 (by rw [e, zero_mul])
  have z1 : Λ (Prod.fst ⁻¹' {β | F β = 1} \ T1) = 0 := by
    refine (measureReal_eq_zero_iff (by finiteness)).1 ?_
    have := measureReal_inter_add_sdiff (μ := Λ) (s := Prod.fst ⁻¹' {β | F β = 1}) meas_T1
    rw [Set.inter_comm, e, one_mul] at this
    linarith
  classical
  refine ⟨fun β => decide (F β = 1), measurable_to_bool ?_, ?_⟩
  · convert mB 1 using 1
    ext β; simp
  · filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 z0, measure_eq_zero_iff_ae_notMem.1 z1]
      with p a b c
    rw [hF] at a
    rcases Real.binEntropy_eq_zero.1 a with a | a
    · have a : F p.1 = 0 := a
      rw [a, decide_eq_false (by norm_num)]
      exact Bool.eq_false_iff.2 fun k => b ⟨k, a⟩
    · have a : F p.1 = 1 := a
      rw [decide_eq_true a]
      by_contra k
      exact c ⟨a, k⟩

/-- Deleting the first pair. -/
def dl (p : R × R) : R × R := (tl p.1, tl p.2)

lemma continuous_tl : Continuous (DZ.Ray.tl : R → R) := continuous_pi fun i => continuous_apply (i + 1)

lemma continuous_dl : Continuous dl :=
  (continuous_tl.comp continuous_fst).prodMk (continuous_tl.comp continuous_snd)

/-- An averaged limit law does not change when the first pair is deleted. -/
theorem IsAvg.shift {Λ : ProbabilityMeasure (R × R)} (h : IsAvg Λ) :
    MeasurePreserving dl (Λ : Measure (R × R)) Λ := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨continuous_dl.measurable, ?_⟩
  have : IsProbabilityMeasure ((Λ : Measure (R × R)).map dl) :=
    ⟨by rw [Measure.map_apply continuous_dl.measurable .univ, Set.preimage_univ, measure_univ]⟩
  refine ext_fd fun m D hD => ?_
  have mD := hD.clopen.isClosed.measurableSet
  have mE := continuous_dl.measurable mD
  rw [measureReal_def, Measure.map_apply continuous_dl.measurable mD]
  have s (n) : (Jn (n + 1) : Measure (R × R)).real (dl ⁻¹' D) = (Jn n : Measure (R × R)).real D := by
    rw [Jn_real _ mE, Jn_real _ mD]
    exact congrArg ENNReal.toReal (fm_tl (measurable_pair n mD) 1)
  have a := (av_shift (g := fun n => (Jn n : Measure (R × R)).real (dl ⁻¹' D))
    (fun _ => measureReal_nonneg) fun _ => measureReal_le_one).comp h1.tendsto_atTop
  have b := tendsto_clopen h2 (hD.clopen.preimage continuous_dl)
  refine tendsto_nhds_unique b ?_
  have c := (tendsto_clopen h2 hD.clopen).sub a
  rw [sub_zero] at c
  refine c.congr fun j => ?_
  simp only [Function.comp_apply, s, Vn_real]
  exact sub_sub_cancel _ _

/-- If the entropy of `τ₁` given the colours vanishes under an averaged limit law, there are no
flips. -/
theorem no_flips {Λ : ProbabilityMeasure (R × R)} (h : IsAvg Λ) (h0 : Hcol (Λ : Measure (R × R)) = 0) :
    ∀ᵐ p ∂(Λ : Measure (R × R)), p.2 = fun _ => false := by
  obtain ⟨t, mt, e⟩ := Hcol_zero _ h0
  refine four_a h (T := fun β i => t (tl^[i] β)) (meas_ray fun i => mt.comp (measurable_tl_iter i)) ?_
  have := ae_all_iff.2 fun i => (h.shift.iterate i).quasiMeasurePreserving.ae e
  filter_upwards [this] with p hp
  have d (i : ℕ) : dl^[i] p = (tl^[i] p.1, tl^[i] p.2) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        Function.iterate_succ_apply']; rfl
  funext i
  have := hp i
  rw [d] at this
  rw [← this]
  change p.2 i = (tl^[i] p.2) 0
  rw [tl_iter_apply, Nat.zero_add]

/-- **Theorem 4(b).** If the averages of `Pr(|W_n(1; v)| odd)` do not tend to 0, some averaged limit
law has `H_Λ(τ₁ | β) > 0`. -/
theorem four_b (h : ¬ Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range (N + 1),
      fm.real {β | (Uw n β).length.bodd = true}) atTop (𝓝 0)) :
    ∃ Λ, IsAvg Λ ∧ 0 < Hcol (Λ : Measure (R × R)) := by
  have s (n) : fm.real {β | (Uw n β).length.bodd = true} = (Jn (n + 1) : Measure (R × R)).real T1 := by
    rw [Jn_real _ meas_T1]
    refine (congrArg ENNReal.toReal (fm_tl (meas_of_agr n fun {β γ} t => ?_) 1)).symm
    change _ = true ↔ _ = true
    rw [Uw, Ew_congr _ _ t]
  have k : ¬ Tendsto (av fun n => (Jn n : Measure (R × R)).real T1) atTop (𝓝 0) := fun k => h (by
    have := (av_shift (g := fun n => (Jn n : Measure (R × R)).real T1)
      (fun _ => measureReal_nonneg) fun _ => measureReal_le_one).add k
    rw [add_zero] at this
    refine this.congr fun N => ?_
    rw [sub_add_cancel, av]
    simp only [s])
  obtain ⟨ε, h0, hε⟩ : ∃ ε > 0, ∃ᶠ N in atTop, ε ≤ (Vn' N : Measure (R × R)).real T1 := by
    by_contra q
    push Not at q
    refine k (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
    · refine Eventually.of_forall fun N => ha.trans_le ?_
      exact (Vn_real N T1).symm.trans_ge measureReal_nonneg
    · filter_upwards [q a ha] with N hN
      exact (Vn_real N T1).symm.trans_lt hN
  obtain ⟨φ, h1, h2⟩ := extraction_of_frequently_atTop hε
  obtain ⟨Λ, ψ, h3, h4⟩ := CompactSpace.tendsto_subseq fun j => Vn' (φ j)
  have hl : IsAvg Λ := ⟨φ ∘ ψ, h1.comp h3, h4⟩
  refine ⟨Λ, hl, lt_of_le_of_ne (Hcol_nonneg _) fun e => ?_⟩
  have big : ε ≤ (Λ : Measure (R × R)).real T1 :=
    ge_of_tendsto' (tendsto_clopen h4 clopen_T1) fun j => h2 (ψ j)
  have : (Λ : Measure (R × R)) T1 = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [no_flips hl e.symm] with p hp k
    have k : p.2 0 = true := k
    rw [hp] at k
    exact Bool.false_ne_true k
  rw [measureReal_def, this, ENNReal.toReal_zero] at big
  linarith

end Kol.Aer
