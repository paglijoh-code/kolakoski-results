import CaBase
import KolakoskiCore.DZDensity

/-! structure/cut-averages, Section 1.2: the laws `σ` (`sm`) and `ν` (`nm`) on rays, their masses on
cylinders, the symmetries (1.3) and the recursion (1.4). For a law `μ`, the note's `μ∘C` is
`μ.map cp`. -/
namespace Kol.Ca
open List hiding cons
open Set MeasureTheory
open DZ.Ray (R tl gi cp Agr Cy nm fm LL SS measurableSet_Cy measurable_tl_iter)
open scoped ENNReal NNReal

/-- The prefix of length n of a ray. -/
scoped notation "ρ" => DZ.Ray.pre
/-- The ray iu. -/
scoped notation "κ" => DZ.Ray.cons

/-- The set [w] of the rays that begin with w. -/
def cy (w : List Bool) : Set R := {x | ρ w.length x = w}

lemma pre_agr {n : ℕ} {x y : R} : ρ n x = ρ n y ↔ Agr n x y :=
  ⟨fun h => DZ.Ray.pre_inj h,fun h => by
    simp only [DZ.Ray.pre]; congr 1; funext i; exact h i i.2⟩
lemma cy_eq (n : ℕ) (v : R) : cy (ρ n v) = Cy n v := by
  ext x; rw [cy,mem_ofPred_eq,DZ.Ray.length_pre]; exact pre_agr
lemma cy_rep (w : List Bool) : ∃ v : R, ρ w.length v = w ∧ cy w = Cy w.length v := by
  obtain ⟨v,h⟩ := DZ.Ray.exists_ray w
  exact ⟨v,h,by rw [← cy_eq,h]⟩
lemma cy_meas (w : List Bool) : MeasurableSet (cy w) := by
  obtain ⟨v,-,h⟩ := cy_rep w; rw [h]; exact measurableSet_Cy _ _
lemma mem_cy_pre (n : ℕ) (x : R) : x ∈ cy (ρ n x) := by
  rw [cy,mem_ofPred_eq,DZ.Ray.length_pre]
@[simp] lemma cy_nil : cy [] = univ := eq_univ_of_forall fun _ => rfl
/-- [w] is the disjoint union of its two children. -/
lemma cy_split (w : List Bool) : cy w = cy (w++[true]) ∪ cy (w++[false]) := by
  ext x
  simp only [cy,mem_ofPred_eq,mem_union,length_append,length_singleton,DZ.Ray.pre_succ]
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [h]; cases x w.length <;> simp
  · rcases h with h | h <;> exact append_inj_left h (DZ.Ray.length_pre _ _)
lemma cy_disj (w : List Bool) : Disjoint (cy (w++[true])) (cy (w++[false])) := by
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  simp only [cy,mem_ofPred_eq,length_append,length_singleton] at h1 h2
  rw [h1] at h2; simp at h2
/-- The two lengths of the note in terms of strings. -/
lemma SS_eq (n : ℕ) (v : R) : SS (n+1) v = S (ρ n v) := by
  rw [SS,DZ.Ray.pre_succ,S_length]
lemma LL_eq (n : ℕ) (v : R) : LL (n+1) v = L (ρ n v) := by
  have : LL (n+1) v = (W true (ρ (n+1) v)).length := by rw [LL,DZ.Wt_eq_W]; rfl
  rw [this,DZ.Ray.pre_succ,L_length]

lemma pre_two {n : ℕ} {v v' : R} {b : Bool} (h : Agr n v' v) (e : v' n = b) :
    ρ (n+1) v' = ρ n v++[b] := by rw [DZ.Ray.pre_succ,pre_agr.2 h,e]
lemma exists_sm : ∃ μ : Measure R, IsProbabilityMeasure μ ∧
    ∀ n v, μ (Cy n v) = ((S (ρ n v):ℝ≥0)/3^n:ℝ≥0) :=
  DZ.Ray.exists_law (fun n v => (S (ρ n v):ℝ≥0)/3^n)
    (fun n v w h => by rw [pre_agr.2 h]) (fun v => by simp [DZ.Ray.pre])
    fun n v v₀ v₁ h0 h1 e0 e1 => by
      rw [pre_two h0 e0,pre_two h1 e1,← add_div,← Nat.cast_add,add_comm,S_snoc,pow_succ]
      push_cast; field_simp
/-- The law σ. -/
noncomputable def sm : Measure R := exists_sm.choose
instance : IsProbabilityMeasure sm := exists_sm.choose_spec.1

/-- σ[w] = S_{m+1}(w)/3^m. -/
lemma sm_cy (w : List Bool) : sm.real (cy w) = sg w := by
  obtain ⟨v,h,e⟩ := cy_rep w
  rw [e,measureReal_def,sm,exists_sm.choose_spec.2,h,sg]; simp
/-- ν[w] = L_{m+1}(w)/(2·3^m). -/
lemma nm_cy (w : List Bool) : nm.real (cy w) = nu w := by
  obtain ⟨v,h,e⟩ := cy_rep w
  rw [e,measureReal_def,DZ.Ray.nm_Cy,LL_eq,h,nu,ENNReal.toReal_ofReal (by positivity)]
/-- 𝔪[w] = 2^{-m}. -/
lemma fm_cy (w : List Bool) : fm.real (cy w) = (1/2)^w.length := by
  obtain ⟨v,h,e⟩ := cy_rep w
  rw [e,measureReal_def,DZ.Ray.fm_Cy,ENNReal.toReal_ofReal (by positivity)]

/-- Two finite laws with the same masses on the cylinders are equal. -/
lemma ext_cy {μ μ' : Measure R} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ w, μ.real (cy w) = μ'.real (cy w)) : μ = μ' :=
  DZ.Ray.ext_Cy fun n v => by
    rw [← cy_eq]; exact (measureReal_eq_measureReal_iff).1 (h _)
/-- A comparison on cylinders holds for all sets. -/
lemma le_cy {μ μ' : Measure R} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {c : ℝ≥0}
    (h : ∀ w, μ.real (cy w) ≤ c*μ'.real (cy w)) (E : Set R) : μ E ≤ c*μ' E := by
  have : μ ≤ c • μ' := DZ.Ray.cyl_le fun n v => by
    rw [← cy_eq,smul_apply,ENNReal.smul_def,smul_eq_mul,
      ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),ENNReal.toReal_mul]
    exact h _
  exact this E

/-! ### The maps on rays -/

@[fun_prop] lemma meas_g (c : Bool) : Measurable (DZ.Ray.g c) :=
  (DZ.Ray.continuous_of_agr fun n => ⟨n,fun _ _ => DZ.Ray.g_congr⟩).measurable
@[fun_prop] lemma meas_gi (c : Bool) : Measurable (gi c) :=
  (DZ.Ray.continuous_of_agr fun n => ⟨n,fun _ _ => DZ.Ray.gi_congr⟩).measurable
@[fun_prop] lemma meas_cp : Measurable cp :=
  (DZ.Ray.continuous_of_agr fun n => ⟨n,fun _ _ => DZ.Ray.cp_congr⟩).measurable
@[fun_prop] lemma meas_tl : Measurable tl := by simpa using measurable_tl_iter 1
@[fun_prop] lemma meas_cons (i : Bool) : Measurable (κ i) :=
  (DZ.Ray.continuous_of_agr fun n => ⟨n,fun v w h k hk => by
    cases k with
    | zero => rfl
    | succ k => exact h k (by omega)⟩).measurable
lemma pre_g (n : ℕ) (c : Bool) (x : R) : ρ n (DZ.Ray.g c x) = g c (ρ n x) :=
  DZ.Ray.pre_g n c x
lemma pre_cons (n : ℕ) (i : Bool) (x : R) : ρ (n+1) (κ i x) = i::ρ n x :=
  DZ.Ray.pre_cons n _
/-- The preimage of a cylinder under a bijection that respects prefixes. -/
lemma preim {f : R → R} {F G : List Bool → List Bool} (hf : ∀ n x, ρ n (f x) = F (ρ n x))
    (h1 : ∀ w, F (G w) = w) (h2 : ∀ w, G (F w) = w) (h3 : ∀ w, (G w).length = w.length)
    (w : List Bool) : f ⁻¹' cy w = cy (G w) := by
  ext x
  simp only [cy,mem_preimage,mem_ofPred_eq,hf,h3]
  exact ⟨fun h => by rw [← h2 (ρ _ x),h],fun h => by rw [h,h1]⟩
lemma cp_cy (w : List Bool) : cp ⁻¹' cy w = cy (J w) :=
  preim (fun n x => DZ.Ray.pre_cp n x) J_J J_J J_length w
lemma gi_cy (c : Bool) (w : List Bool) : gi c ⁻¹' cy w = cy (g c w) := by
  have h (n x) : ρ n (gi c x) = J (g c (J (ρ n x))) := by
    rw [← DZ.Ray.cp_g_cp,DZ.Ray.pre_cp,pre_g,DZ.Ray.pre_cp]
  refine preim (F := fun u => J (g c (J u))) h (fun w => ?_) (fun w => ?_) (fun w => g_length c w) w
  · exact JgJg c w
  · exact gJgJ c w
lemma g_cy (c : Bool) (w : List Bool) : DZ.Ray.g c ⁻¹' cy w = cy (J (g c (J w))) :=
  preim (fun n x => pre_g n c x) (gJgJ c) (JgJg c) (fun w => by simp) w
lemma cons_cy (i j : Bool) (w : List Bool) :
    κ i ⁻¹' cy (j::w) = if i = j then cy w else ∅ := by
  ext x
  simp only [cy,mem_preimage,mem_ofPred_eq,length_cons,pre_cons,List.cons.injEq]
  split_ifs with h <;> simp [h]

lemma real_map {μ : Measure R} {f : R → R} (hf : Measurable f) {E : Set R} (hE : MeasurableSet E) :
    (μ.map f).real E = μ.real (f ⁻¹' E) := by
  rw [measureReal_def,Measure.map_apply hf hE,measureReal_def]
instance map_cp {μ : Measure R} [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map cp) :=
  (Measure.isProbabilityMeasure_map_iff meas_cp.aemeasurable).2 inferInstance
lemma map_cp_cp (μ : Measure R) : (μ.map cp).map cp = μ := by
  rw [Measure.map_map meas_cp meas_cp]
  have : cp ∘ cp = id := funext DZ.Ray.cp_cp
  rw [this,Measure.map_id]
lemma cpm_cy (μ : Measure R) (w : List Bool) : (μ.map cp).real (cy w) = μ.real (cy (J w)) := by
  rw [real_map meas_cp (cy_meas w),cp_cy]

/-- (1.3): σ∘C = σ∘g₁⁻¹. -/
lemma sm_cp : sm.map cp = sm.map (DZ.Ray.g false) := by
  have : IsProbabilityMeasure (sm.map (DZ.Ray.g false)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_g _).aemeasurable).2 inferInstance
  refine ext_cy fun w => ?_
  rw [cpm_cy,real_map (meas_g _) (cy_meas w),g_cy,sm_cy,sm_cy,sg_refl]
/-- (1.3): ν∘C = ν∘g₂⁻¹. -/
lemma nm_cp : nm.map cp = nm.map (DZ.Ray.g true) := by
  have : IsProbabilityMeasure (nm.map (DZ.Ray.g true)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_g _).aemeasurable).2 inferInstance
  refine ext_cy fun w => ?_
  rw [cpm_cy,real_map (meas_g _) (cy_meas w),g_cy,nm_cy,nm_cy,nu_refl]
/-- (1.3): σ ≤ 2ν. -/
lemma sm_le (E : Set R) : sm E ≤ 2*nm E := by
  have := le_cy (μ := sm) (μ' := nm) (c := 2) (fun w => by
    rw [sm_cy,nm_cy]; exact sg_le w) E
  exact_mod_cast this
lemma sm_ac : sm ≪ nm := fun E h => by
  have := sm_le E; rw [h,mul_zero] at this; exact le_antisymm this (zero_le)

/-- Measures of a set by its two parts. -/
lemma parts (S : Set R) (i : Bool) (E : Set R) (h : S = κ i '' E) :
    κ i ⁻¹' S = E ∧ κ (!i) ⁻¹' S = ∅ := by
  subst h
  refine ⟨preimage_image_eq _ fun x y e => ?_,?_⟩
  · have := congrArg tl e; simpa using this
  · ext x
    refine ⟨fun ⟨y,_,h⟩ => ?_,fun h => h.elim⟩
    have := congrFun h 0; cases i <;> simp at this

/-- (1.4) for σ, for all sets: σ(S) = σ(S₁)/3+2ν(S₂)/3, S_i = {u : iu ∈ S}. -/
theorem sm_rec {S : Set R} (hS : MeasurableSet S) :
    sm.real S = sm.real (κ false ⁻¹' S)/3+2*nm.real (κ true ⁻¹' S)/3 := by
  have e : sm = (1/3:ℝ≥0)•sm.map (κ false)+(2/3:ℝ≥0)•nm.map (κ true) := by
    refine ext_cy fun w => ?_
    rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
      real_map (meas_cons _) (cy_meas w),real_map (meas_cons _) (cy_meas w)]
    cases w with
    | nil => simp; norm_num
    | cons j u =>
      rw [cons_cy,cons_cy,sm_cy]
      cases j
      · simp [sm_cy,sg_false]; ring
      · simp [nm_cy,sg_true]; ring
  conv_lhs => rw [e]
  rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
    real_map (meas_cons _) hS,real_map (meas_cons _) hS]
  push_cast; ring
/-- (1.4) for ν, for all sets; `gi c ⁻¹' E` is `g_c E`. -/
theorem nm_rec {S : Set R} (hS : MeasurableSet S) : nm.real S =
    (sm.real (κ false ⁻¹' S)+sm.real (gi false ⁻¹' (κ false ⁻¹' S)))/6+
    (nm.real (κ true ⁻¹' S)+nm.real (gi true ⁻¹' (κ true ⁻¹' S)))/3 := by
  have e : nm = ((1/6:ℝ≥0)•sm.map (κ false)+(1/6:ℝ≥0)•sm.map (κ false ∘ gi false))+
      ((1/3:ℝ≥0)•nm.map (κ true)+(1/3:ℝ≥0)•nm.map (κ true ∘ gi true)) := by
    refine ext_cy fun w => ?_
    rw [measureReal_add_apply,measureReal_add_apply,measureReal_add_apply,
      measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
    rw [real_map (meas_cons _) (cy_meas w),real_map (meas_cons _) (cy_meas w),
      real_map ((meas_cons _).comp (meas_gi _)) (cy_meas w),
      real_map ((meas_cons _).comp (meas_gi _)) (cy_meas w),preimage_comp,preimage_comp]
    cases w with
    | nil => simp; norm_num
    | cons j u =>
      rw [cons_cy,cons_cy,nm_cy]
      cases j
      · simp [sm_cy,gi_cy,nu_false]; ring
      · simp [nm_cy,gi_cy,nu_true]; ring
  conv_lhs => rw [e]
  rw [measureReal_add_apply,measureReal_add_apply,measureReal_add_apply,
    measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
  rw [real_map (meas_cons _) hS,real_map (meas_cons _) hS,
    real_map ((meas_cons _).comp (meas_gi _)) hS,
    real_map ((meas_cons _).comp (meas_gi _)) hS,preimage_comp,preimage_comp]
  push_cast; ring

/-- Single rays have mass 0: ν[w] ≤ (2/3)^m. -/
lemma nu_le (w : List Bool) : nu w ≤ (2/3)^w.length := by
  have h : (L w:ℝ) ≤ 2^(w.length+1) := by exact_mod_cast L_le w
  rw [nu,div_le_iff₀ (by positivity),div_pow]
  refine h.trans (le_of_eq ?_); rw [pow_succ]; field_simp
theorem no_atoms (x : R) : nm {x} = 0 ∧ sm {x} = 0 := by
  have h : nm {x} = 0 := by
    have q : nm.real {x} ≤ 0 := by
      refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3:ℝ)) (by norm_num)
        (by norm_num)) fun n => ?_
      have := nu_le (ρ n x)
      rw [DZ.Ray.length_pre,← nm_cy] at this
      exact (measureReal_mono (singleton_subset_iff.2 (mem_cy_pre n x))).trans this
    have : nm.real {x} = 0 := le_antisymm q measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 this
  exact ⟨h,sm_ac h⟩
end Kol.Ca
