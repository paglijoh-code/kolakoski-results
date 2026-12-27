import FLMass

/-! information-gap, Theorem A(1), and odometer-dichotomy, Corollary 2, over {1,2}: if Dekking's
law ν is not ergodic, its ergodic decomposition has no atoms, so there are uncountably many ergodic
laws on X. -/
namespace Kol.Od
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl)
variable {ξ η θ : Law}

lemma map_cpl_cpl (θ : Law) : (θ.map cpl).map cpl = θ := by
  rw [Measure.map_map measurable_cpl' measurable_cpl']
  have : cpl ∘ cpl = id := funext OM.cpl_cpl
  rw [this,Measure.map_id]

/-- The laws that agree with θ on a countable generating algebra. -/
def Same (θ : Law) : Set Law :=
  {η | ∀ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℤ → Bool)), η s = θ s}

lemma alg_eq : MeasurableSpace.generateFrom
    (generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℤ → Bool))) =
      (inferInstance : MeasurableSpace (ℤ → Bool)) := by
  rw [generateFrom_generateSetAlgebra_eq,MeasurableSpace.generateFrom_countableGeneratingSet]

lemma measurable_Same (θ : Law) : MeasurableSet (Same θ) := by
  have hc := countable_generateSetAlgebra
    (MeasurableSpace.countable_countableGeneratingSet (α := ℤ → Bool))
  have : Same θ = ⋂ s ∈ generateSetAlgebra (MeasurableSpace.countableGeneratingSet (ℤ → Bool)),
      {η : Law | η s = θ s} := by ext η; simp [Same]
  rw [this]
  refine .biInter hc fun s h => ?_
  have m : MeasurableSet s := by
    have := MeasurableSpace.measurableSet_generateFrom h; rwa [alg_eq] at this
  exact Measure.measurable_coe m (measurableSet_singleton _)

lemma mem_Same (h : Gd η) (h' : Gd θ) : η ∈ Same θ ↔ η = θ := by
  have := MX.prob h.1
  have := MX.prob h'.1
  constructor
  · intro a
    exact ext_of_generate_finite _ alg_eq.symm
      (fun _ hs _ ht _ => isSetAlgebra_generateSetAlgebra.inter_mem hs ht) a (by simp)
  · rintro rfl s _; rfl

noncomputable def one (θ : Law) : Law → ℝ := (Same θ).indicator fun _ => 1

lemma measurable_one (θ : Law) : Measurable (one θ) := measurable_const.indicator (measurable_Same θ)
lemma one_bd (θ η : Law) : |one θ η| ≤ 1 := by
  unfold one; by_cases h : η ∈ Same θ <;> simp [h]
lemma one_nn (θ η : Law) : 0 ≤ one θ η := by
  unfold one; by_cases h : η ∈ Same θ <;> simp [h]
open Classical in
lemma one_val (h : Gd η) (h' : Gd θ) : one θ η = if η = θ then 1 else 0 := by
  unfold one
  rw [indicator_apply]
  exact if_congr (mem_Same h h') rfl rfl

/-- The mass of a law in the ergodic decomposition of ν. -/
noncomputable def ma (θ : Law) : ℝ := Ex (one θ)

lemma ma_int (θ : Law) : Integrable (fun ω => one θ (Kp ω)) nu :=
  ex_int (measurable_one θ) fun η _ => one_bd θ η

lemma ma_le (θ : Law) : ma θ ≤ 1 := by
  have a := integral_mono (ma_int θ) (integrable_const (1:ℝ)) fun ω => (abs_le.1 (one_bd θ (Kp ω))).2
  simpa [ma,Ex] using a

lemma ma_cpl (h : Gd θ) : ma (θ.map cpl) = ma θ := by
  classical
  unfold ma
  rw [← ex_cpl (measurable_one θ)]
  refine ex_congr fun η g => ?_
  rw [one_val g h.cpl,one_val g.cpl h]
  refine if_congr ⟨?_,?_⟩ rfl rfl
  · rintro rfl; exact map_cpl_cpl _
  · rintro rfl; exact (map_cpl_cpl _).symm

/-- The mass of the derived law, before the bound on the mean. -/
lemma ma_palm (h : Gd ξ) : Ex (fun η => one (Palm ξ) (Palm η)) = 2/3*mb (Palm ξ)*ma (Palm ξ) := by
  classical
  have a := ex_palm (measurable_one (Palm ξ))
  have p := (mb_bounds h.palm.1).1
  have e : Ex (fun η => one (Palm ξ) (Palm η)/mb (Palm η)) =
      Ex (fun η => (mb (Palm ξ))⁻¹*one (Palm ξ) (Palm η)) := by
    refine ex_congr fun η g => ?_
    rw [one_val g.palm h.palm]
    by_cases c : Palm η = Palm ξ
    · rw [ite_eq_left c,c]; ring
    · rw [ite_eq_right c]; ring
  have f : Ex (fun η => (mb (Palm ξ))⁻¹*one (Palm ξ) (Palm η)) =
      (mb (Palm ξ))⁻¹*Ex (fun η => one (Palm ξ) (Palm η)) := integral_const_mul _ _
  rw [e,f] at a
  change _ = 2/3*mb (Palm ξ)*Ex (one (Palm ξ))
  field_simp at a ⊢
  linarith

lemma pal_int (θ : Law) : Integrable (fun ω => one θ (Palm (Kp ω))) nu :=
  ex_int (Φ := fun η => one θ (Palm η)) ((measurable_one θ).comp measurable_Palm)
    fun η _ => one_bd θ (Palm η)

/-- The free step. -/
lemma step_free (h : Gd ξ) : 9/10*ma ξ ≤ ma (Palm ξ) := by
  classical
  have a : ma ξ ≤ Ex (fun η => one (Palm ξ) (Palm η)) := by
    refine integral_mono_ae (ma_int ξ) (pal_int _) ?_
    filter_upwards [kp_good] with ω g
    rw [one_val g h,one_val g.palm h.palm]
    by_cases c : Kp ω = ξ
    · simp [c]
    · rw [ite_eq_right c]; split_ifs <;> norm_num
  rw [ma_palm h] at a
  have b := mb_bounds h.palm.1
  have n : 0 ≤ ma (Palm ξ) := integral_nonneg fun ω => one_nn _ _
  nlinarith

/-- The locked step. -/
lemma step_locked (h : Gd ξ) (d : ξ.map cpl ≠ ξ) : 9/5*ma ξ ≤ ma (Palm ξ) := by
  classical
  have a : ma ξ+ma (ξ.map cpl) ≤ Ex (fun η => one (Palm ξ) (Palm η)) := by
    have i : ma ξ+ma (ξ.map cpl) = ∫ ω, (one ξ (Kp ω)+one (ξ.map cpl) (Kp ω)) ∂nu :=
      (integral_add (ma_int ξ) (ma_int _)).symm
    rw [i]
    refine integral_mono_ae ((ma_int ξ).add (ma_int _)) (pal_int _) ?_
    filter_upwards [kp_good] with ω g
    rw [one_val g h,one_val g h.cpl,one_val g.palm h.palm]
    by_cases c : Kp ω = ξ
    · rw [c,ite_eq_left rfl,ite_eq_left rfl,ite_eq_right d.symm]; norm_num
    · rw [ite_eq_right c]
      by_cases e : Kp ω = ξ.map cpl
      · rw [ite_eq_left e,e,DZ.Ray.palm_cpl h.1,ite_eq_left rfl]; norm_num
      · rw [ite_eq_right e]; split_ifs <;> norm_num
  rw [ma_palm h,ma_cpl h] at a
  have b := mb_bounds h.palm.1
  have n : 0 ≤ ma (Palm ξ) := integral_nonneg fun ω => one_nn _ _
  nlinarith

/-- **information-gap, Theorem A(1).** If ν is not ergodic, no ergodic law has positive mass in its
decomposition. -/
theorem no_atoms (hn : ¬Ergodic (zsh 1) nu) (h : Gd ξ) : ma ξ = 0 := by
  by_contra z
  have pos : 0 < ma ξ := lt_of_le_of_ne (integral_nonneg fun ω => one_nn _ _) (Ne.symm z)
  obtain ⟨j,hj⟩ : ∃ j, (Palm^[j] ξ).map cpl ≠ Palm^[j] ξ := by
    by_contra! c; exact hn (lemma1_5 h.1 h.2 c).2
  have p0 : ∀ i, 0 < ma (Palm^[i] ξ) := by
    intro i
    induction i with
    | zero => exact pos
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      linarith [step_free (h.iter i)]
  have next : ∀ i, (Palm^[i] ξ).map cpl ≠ Palm^[i] ξ →
      ∃ i', (Palm^[i'] ξ).map cpl ≠ Palm^[i'] ξ ∧
        8/5*ma (Palm^[i] ξ) ≤ ma (Palm^[i'] ξ) := by
    intro i d
    have g := h.iter i
    have g1 := h.iter (i+1)
    have g2 := h.iter (i+2)
    have q := p0 i
    have s := step_locked g d
    have e1 : Palm^[i+1] ξ = Palm (Palm^[i] ξ) := Function.iterate_succ_apply' _ _ _
    have e2 : Palm^[i+2] ξ = Palm (Palm^[i+1] ξ) := Function.iterate_succ_apply' _ _ _
    rcases (locked_after g.1 g.2 d).2 with l | l
    · refine ⟨i+1,fun c => (lemma1_3 g1.1 g1.2).1 c ?_,?_⟩
      · rw [e1]; exact l
      · rw [e1]; linarith
    · refine ⟨i+2,fun c => (lemma1_3 g2.1 g2.2).1 c ?_,?_⟩
      · rw [e2,e1]; exact l
      · have t := step_free g1
        rw [e2]; rw [e1] at t ⊢; linarith
  have far : ∀ n : ℕ, ∃ i, (Palm^[i] ξ).map cpl ≠ Palm^[i] ξ ∧
      (8/5:ℝ)^n*ma (Palm^[j] ξ) ≤ ma (Palm^[i] ξ) := by
    intro n
    induction n with
    | zero => exact ⟨j,hj,by simp⟩
    | succ n ih =>
      obtain ⟨i,d,b⟩ := ih
      obtain ⟨i',d',b'⟩ := next i d
      exact ⟨i',d',by rw [pow_succ]; linarith⟩
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (1/ma (Palm^[j] ξ)) (by norm_num : (1:ℝ) < 8/5)
  obtain ⟨i,-,b⟩ := far n
  rw [div_lt_iff₀ (p0 j)] at hn'
  linarith [ma_le (Palm^[i] ξ)]

/-- If ν is not ergodic there are uncountably many ergodic laws on X. -/
theorem uncountable_laws (hn : ¬Ergodic (zsh 1) nu) : ¬{η : Law | Gd η}.Countable := by
  classical
  intro c
  have a : ∀ᵐ ω ∂nu, ∀ η ∈ {η : Law | Gd η}, Kp ω ≠ η := by
    refine (ae_ball_iff c).2 fun η g => ?_
    have z := no_atoms hn g
    have i := (integral_eq_zero_iff_of_nonneg (fun ω => one_nn η (Kp ω)) (ma_int η)).1 z
    filter_upwards [i,kp_good] with ω b k e
    have b : one η (Kp ω) = 0 := b
    rw [one_val k g,ite_eq_left e] at b
    exact one_ne_zero b
  obtain ⟨ω,b,k⟩ := (a.and kp_good).exists
  exact b _ k rfl

#print axioms no_atoms
#print axioms uncountable_laws
end Kol.Od
