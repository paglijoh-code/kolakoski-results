import AerLaw

/-! Theorem 3(a) of `results/measures/almost-every-row`. -/
namespace Kol.Aer
open Kol.DZ Kol.DZ.Ray List MeasureTheory Filter Topology
open scoped ENNReal

variable {β γ : R} {n m : ℕ} {c : Bool} {u v w : List Bool} {y : ℕ → Bool}

/-- The colours and all flips but the first one. -/
def rest (p : R × R) : R × R := (p.1, tl p.2)

lemma measurable_rest : Measurable rest :=
  measurable_fst.prodMk (Ct.measurable_tl'.comp measurable_snd)

/-- The σ-algebra of `β, τ₂, τ₃, …`. -/
@[instance_reducible] def Sr : MeasurableSpace (R × R) := MeasurableSpace.comap rest inferInstance

lemma Sr_le : Sr ≤ (inferInstance : MeasurableSpace (R × R)) := measurable_rest.comap_le

/-- The event `τ₁ = 1`. -/
def T1 : Set (R × R) := {p | p.2 0 = true}

lemma meas_T1 : MeasurableSet T1 := measurable_snd (meas_letter 0 true)

/-- The conditional entropy, in bits, of an event given a σ-algebra. -/
noncomputable def Hb (Λ : Measure (R × R)) (s : MeasurableSpace (R × R)) (A : Set (R × R)) : ℝ :=
  (∫ p, Real.binEntropy ((Λ[A.indicator (fun _ => (1 : ℝ)) | s]) p) ∂Λ) / Real.log 2

/-- `H_Λ(τ₁ | β, τ₂, τ₃, …)` in bits. -/
noncomputable def Hrest (Λ : Measure (R × R)) : ℝ := Hb Λ Sr T1

lemma theta_mem (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] {A : Set (R × R)}
    (hA : MeasurableSet A) (s : MeasurableSpace (R × R)) :
    ∀ᵐ p ∂Λ, (Λ[A.indicator (fun _ => (1 : ℝ)) | s]) p ∈ Set.Icc 0 1 := by
  have i : Integrable (A.indicator fun _ => (1 : ℝ)) Λ := (integrable_const 1).indicator hA
  have a := condExp_mono (m := s) (integrable_zero _ _ Λ) i
    (Eventually.of_forall fun p => Set.indicator_nonneg (fun _ _ => zero_le_one) p)
  rw [condExp_zero] at a
  by_cases hs : s ≤ Prod.instMeasurableSpace
  · have b := condExp_mono (m := s) i (integrable_const (1 : ℝ))
      (Eventually.of_forall fun p => Set.indicator_le_self' (fun _ _ => zero_le_one) p)
    rw [condExp_const hs] at b
    filter_upwards [a, b] with p a b using ⟨a, b⟩
  · rw [condExp_of_not_le hs]
    exact Eventually.of_forall fun p => ⟨le_rfl, zero_le_one⟩

lemma int_ent (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] {A : Set (R × R)}
    (hA : MeasurableSet A) (s : MeasurableSpace (R × R)) :
    Integrable (fun p => Real.binEntropy ((Λ[A.indicator (fun _ => (1 : ℝ)) | s]) p)) Λ := by
  refine Integrable.of_bound (C := Real.log 2)
    (Real.binEntropy_continuous.comp_aestronglyMeasurable integrable_condExp.1) ?_
  filter_upwards [theta_mem Λ hA s] with p hp
  rw [Real.norm_of_nonneg (Real.binEntropy_nonneg hp.1 hp.2)]
  exact Real.binEntropy_le_log_two

/-- The entropy is at most the probability that the event is not decided. -/
lemma ent_le (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] :
    Hrest Λ ≤ Λ.real {p | (Λ[T1.indicator (fun _ => (1 : ℝ)) | Sr]) p ∈ Set.Ioo 0 1} := by
  have l : 0 < Real.log 2 := Real.log_pos one_lt_two
  have mU : MeasurableSet {p | (Λ[T1.indicator (fun _ => (1 : ℝ)) | Sr]) p ∈ Set.Ioo 0 1} :=
    (stronglyMeasurable_condExp.mono Sr_le).measurable measurableSet_Ioo
  rw [Hrest, Hb, div_le_iff₀ l]
  have := integral_mono_ae (int_ent Λ meas_T1 Sr)
    ((integrable_const (μ := Λ) (Real.log 2)).indicator mU) (by
      filter_upwards [theta_mem Λ meas_T1 Sr] with p hp
      by_cases t : p ∈ {p | (Λ[T1.indicator (fun _ => (1 : ℝ)) | Sr]) p ∈ Set.Ioo 0 1}
      · rw [Set.indicator_of_mem t]; exact Real.binEntropy_le_log_two
      · rw [Set.indicator_of_notMem t]
        refine (Real.binEntropy_eq_zero.2 ?_).le
        by_contra k
        rw [not_or] at k
        exact t ⟨lt_of_le_of_ne hp.1 (Ne.symm k.1), lt_of_le_of_ne hp.2 k.2⟩)
  rwa [integral_indicator_const _ mU, smul_eq_mul] at this

/-- Where `τ₁` is not decided by the rest, both values are possible. -/
lemma both (Λ : Measure (R × R)) [IsProbabilityMeasure Λ] {p : R × R → Prop} (h : ∀ᵐ q ∂Λ, p q) :
    ∀ᵐ q ∂Λ, (Λ[T1.indicator (fun _ => (1 : ℝ)) | Sr]) q ∈ Set.Ioo 0 1 →
      ∀ i, p (q.1, Ray.cons i (tl q.2)) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null h
  let θ := Λ[T1.indicator (fun _ => (1 : ℝ)) | Sr]
  let g (i : Bool) (q : R × R) : R × R := (q.1, Ray.cons i q.2)
  have mg (i) : Measurable (g i) := measurable_fst.prodMk ((Ct.measurable_cons i).comp measurable_snd)
  let B (i : Bool) : Set (R × R) := rest ⁻¹' (g i ⁻¹' N)
  have mB (i) : MeasurableSet[Sr] (B i) := ⟨_, mg i h2, rfl⟩
  have i1 : Integrable (T1.indicator fun _ => (1 : ℝ)) Λ := (integrable_const 1).indicator meas_T1
  have eta (q : R × R) : (q.1, Ray.cons (q.2 0) (tl q.2)) = q :=
    Prod.ext rfl (funext fun k => by cases k <;> rfl)
  have e (i) : ∫ q in B i, θ q ∂Λ = Λ.real (T1 ∩ B i) := by
    rw [setIntegral_condExp Sr_le i1 (mB i), integral_indicator_const _ meas_T1, smul_eq_mul, mul_one,
      measureReal_restrict_apply meas_T1]
  have z (i) : Λ ({q | q.2 0 = i} ∩ B i) = 0 := measure_mono_null (fun q hq => by
    have : g i (rest q) = q := by
      change (q.1, Ray.cons i (tl q.2)) = q
      rw [← show q.2 0 = i from hq.1]; exact eta q
    have k : g i (rest q) ∈ N := hq.2
    rwa [this] at k) h3
  have iθ : Integrable θ Λ := integrable_condExp
  have t1 : ∀ᵐ q ∂Λ, q ∈ B true → θ q = 0 := by
    have : ∫ q in B true, θ q ∂Λ = 0 := by
      rw [e, measureReal_def, show T1 ∩ B true = {q | q.2 0 = true} ∩ B true from rfl, z,
        ENNReal.toReal_zero]
    have k := (setIntegral_eq_zero_iff_of_nonneg_ae (by
      refine ae_restrict_of_ae ?_
      filter_upwards [theta_mem Λ meas_T1 Sr] with q hq using hq.1) iθ.integrableOn).1 this
    exact (ae_restrict_iff' (Sr_le _ (mB true))).1 k
  have t0 : ∀ᵐ q ∂Λ, q ∈ B false → θ q = 1 := by
    have : ∫ q in B false, (1 - θ q) ∂Λ = 0 := by
      rw [integral_sub (integrable_const 1).integrableOn iθ.integrableOn, e, integral_const,
        smul_eq_mul, mul_one, measureReal_restrict_apply .univ, Set.univ_inter, sub_eq_zero]
      have k := measureReal_inter_add_sdiff (μ := Λ) (s := B false) meas_T1
      rw [show B false \ T1 = {q | q.2 0 = false} ∩ B false by
        ext q; simp only [T1, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
        exact and_comm, measureReal_def _ (_ ∩ B false), z, ENNReal.toReal_zero, add_zero,
        Set.inter_comm] at k
      exact k.symm
    have k := (setIntegral_eq_zero_iff_of_nonneg_ae (by
      refine ae_restrict_of_ae ?_
      filter_upwards [theta_mem Λ meas_T1 Sr] with q hq using sub_nonneg.2 hq.2)
      ((integrable_const 1).sub iθ).integrableOn).1 this
    filter_upwards [(ae_restrict_iff' (Sr_le _ (mB false))).1 k] with q hq hb
    have : 1 - θ q = 0 := hq hb
    linarith
  filter_upwards [t0, t1] with q a b hq i
  by_contra k
  have : q ∈ B i := h1 k
  cases i
  · exact hq.2.ne (a this)
  · exact hq.1.ne' (b this)

/-- **Theorem 3(a)**, for every law with the three properties of a limit law. -/
theorem three_a' {Λ : ProbabilityMeasure (R × R)} (f : Fairly (Λ : Measure (R × R)))
    (h : 2 / 5 < Hrest (Λ : Measure (R × R))) : ∀ᵐ β ∂fm, Fu (Phi β) := by
  refine full_of_closed (h.trans_le ((ent_le _).trans ?_))
  have mC : MeasurableSet {β | Cl (Phi β)} := measurable_Phi meas_Cl
  rw [show fm.real {β | Cl (Phi β)} = (Λ : Measure (R × R)).real (Prod.fst ⁻¹' {β | Cl (Phi β)}) by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_fst mC, f.fst]]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have g2 : ∀ᵐ p ∂(Λ : Measure (R × R)), Gd (xo p.1 p.2) :=
    ae_of_ae_map continuous_xo.measurable.aemeasurable (f.xor ▸ ae_Gd)
  filter_upwards [both _ f.cross, both _ g2] with p a b hp
  have a := a hp
  have b := b hp
  have e : Phi (xo p.1 (Ray.cons true (tl p.2))) = co (Phi (xo p.1 (Ray.cons false (tl p.2)))) := by
    rw [Phi_Ex (b true), Phi_Ex (b false), ← Ex_not]
    have : xo p.1 (Ray.cons true (DZ.Ray.tl p.2)) 0 = !xo p.1 (Ray.cons false (DZ.Ray.tl p.2)) 0 := by
      change (p.1 0 ^^ true) = !(p.1 0 ^^ false)
      cases p.1 0 <;> rfl
    rw [this]; rfl
  have cc {y : ℕ → Bool} {w : List Bool} (hw : Oy y w) : Oy (co y) (cw w) := by
    obtain ⟨i, hi⟩ := hw
    refine ⟨i, ?_⟩
    conv_rhs => rw [← hi]
    rw [length_cw]; simp [sg, pr, DZ.Ray.pre, co, cw]; rfl
  intro w hw
  refine (a true (cw w)).2 ?_
  rw [e]
  exact cc ((a false w).1 hw)

/-- **Theorem 3(a).** -/
theorem three_a {Λ : ProbabilityMeasure (R × R)} (hl : IsLim Λ ∨ IsAvg Λ)
    (h : 2 / 5 < Hrest (Λ : Measure (R × R))) : ∀ᵐ β ∂fm, Fu (Phi β) :=
  three_a' (hl.elim IsLim.fairly IsAvg.fairly) h

/-- **Theorem 3(c).** If almost every `Φ(β)` is full, then two smooth words occur one after the
other in some smooth word. -/
theorem three_c (h : ∀ᵐ β ∂fm, Fu (Phi β)) {u w : List Bool} (hu : DB.Smooth u) (hw : DB.Smooth w) :
    ∃ a b c, DB.Smooth (a ++ u ++ b ++ w ++ c) := by
  have lim {w : List Bool} (hw : DB.Smooth w) :
      Tendsto (fun n => fm.real (Oe [false] w n)) atTop (𝓝 1) := by
    have t := (ep_tendsto w).const_sub 1
    rw [sub_zero] at t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun n => ?_)
      fun n => measureReal_le_one
    have o : fm.real {β | Oy (Phi β) w} = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff (meas_OyPhi w)).1 (by
        filter_upwards [h] with β hf using hf w hw), ENNReal.toReal_one]
    have := measureReal_mono (μ := fm) (s₁ := {β | Oy (Phi β) w})
      (s₂ := ({β | Oy (Phi β) w} \ Oe [false] w n) ∪ Oe [false] w n) fun β hb => by
        by_cases k : β ∈ Oe [false] w n
        · exact .inr k
        · exact .inl ⟨hb, k⟩
    have k := this.trans (measureReal_union_le _ _)
    rw [o] at k
    change 1 - ep w n ≤ _
    change 1 ≤ ep w n + _ at k
    linarith
  obtain ⟨n, h1, h2⟩ := (((lim hu).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))).and
    ((lim hw).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))).exists
  have e : fm.real (fl n ⁻¹' Oe [false] w n) = fm.real (Oe [false] w n) :=
    congrArg ENNReal.toReal (fm_fl n (Oe_meas _ _ _))
  obtain ⟨β, b1, b2⟩ : (Oe [false] u n ∩ fl n ⁻¹' Oe [false] w n).Nonempty := by
    by_contra k
    rw [Set.not_nonempty_iff_eq_empty] at k
    have := measureReal_union_add_inter (μ := fm) (s := Oe [false] u n) (fl_meas w n)
    rw [k, measureReal_empty, e] at this
    have := measureReal_le_one (μ := fm) (s := Oe [false] u n ∪ fl n ⁻¹' Oe [false] w n)
    linarith
  obtain ⟨a, b, e1⟩ : u <:+: Uw n β := b1
  obtain ⟨a', b', e2⟩ : w <:+: Uw n (fl n β) := b2
  refine ⟨a, b ++ a', b', ?_⟩
  have := cross [false] n β
  rw [show Ew [false] n (fl n β) = Uw n (fl n β) from rfl, ← e1, ← e2] at this
  have s : DB.Smooth (Ew [false, false] n β) := by
    rw [Ew_eq, show [false, false] = W true [false] from rfl]
    exact smooth_Wf _ (smooth_W _ _)
  rw [this] at s
  simpa only [append_assoc] using s

end Kol.Aer
