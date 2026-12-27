import FLMass

/-! dekking-law, Lemma 2.1(c), (d): the digits of a point under Dekking's law are independent and
uniform. The derived point has the law `np` = (2 x₀/3)·nu, which the derivative keeps and for which
the derivative is ergodic. -/
namespace Kol.Dk
open Kol.TT Kol.TZ Kol.FG Kol.FL Set MeasureTheory Filter Topology
open Kol.OM (cpl Dz_cpl)
variable {E F A : Set (ℤ → Bool)} {x y : ℤ → Bool} {a : Bool}

/-- Sites with the letter `b`. -/
def at0 (b : Bool) : Set (ℤ → Bool) := {x | x 0 = b}
lemma meas_at0 (b : Bool) : MeasurableSet (at0 b) := measurableSet_letter b

/-- The letter above a digit. -/
def lt (d : Fin 3) : Bool := decide (d ≠ 0)

lemma lt_inj : ∀ d z : Fin 3, d ≠ 2 → lt d = lt z → z ≠ 2 → z = d := by decide

lemma start_mass (hE : MeasurableSet E) : nu.real (Bs ∩ Dz ⁻¹' E) = 2/3*nu.real E := by
  have h := Palm_real nu hE
  rw [Palm_nu,nu_Bs] at h
  rw [h]; ring

lemma start_letter (hE : MeasurableSet E) (a : Bool) :
    nu.real (Bs ∩ Dz ⁻¹' E ∩ at0 a) = 1/3*nu.real E := by
  have k (b : Bool) : nu.real (Bs ∩ Dz ⁻¹' E ∩ at0 b) = nu.real (Bs ∩ Dz ⁻¹' E ∩ at0 (!b)) := by
    have m : MeasurableSet (Bs ∩ Dz ⁻¹' E ∩ at0 b) :=
      (measurableSet_Bs.inter (measurable_Dz hE)).inter (meas_at0 b)
    have h : (nu.map cpl).real (Bs ∩ Dz ⁻¹' E ∩ at0 b) = nu.real (Bs ∩ Dz ⁻¹' E ∩ at0 b) :=
      congrArg (fun q : Law => q.real (Bs ∩ Dz ⁻¹' E ∩ at0 b)) nu_cpl
    rw [← h,map_measureReal_apply measurable_cpl' m]
    congr 1
    ext x
    have e : cpl x ∈ Bs ↔ x ∈ Bs := by rw [mem_Bs_iff,mem_Bs_iff,isRS_cpl]
    simp only [mem_preimage,Set.mem_inter_iff,e,Dz_cpl,at0,Set.mem_ofPred_eq,OM.cpl]
    cases x 0 <;> cases b <;> simp
  have s := measureReal_inter_add_sdiff (μ := nu) (s := Bs ∩ Dz ⁻¹' E) (meas_at0 a)
  have d : (Bs ∩ Dz ⁻¹' E) \ at0 a = Bs ∩ Dz ⁻¹' E ∩ at0 (!a) := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_inter_iff,at0,Set.mem_ofPred_eq]
    cases x 0 <;> cases a <;> simp
  rw [d,← k a,start_mass hE] at s
  linarith

lemma dig_spec (hx : x ∈ Xs) : (dig x ≠ 2 ↔ x ∈ Bs) ∧ DD x 0 = lt (dig x) := by
  refine ⟨?_,by rw [DD_zero (noTri_of_mem_Xs hx),lt]⟩
  rw [Ne,dig_eq_two_iff,mem_Bs_iff,IsRS]
  rcases st_cases x with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [h,k]

/-- **Lemma 2.1(d)**, digit by digit. -/
theorem digit_law (hE : MeasurableSet E) (a : Bool) (d : Fin 3) :
    nu.real (at0 a ∩ {x | dig x = d} ∩ DD ⁻¹' E) = 1/3*nu.real (E ∩ at0 (lt d)) := by
  have hm := hE.inter (meas_at0 (lt d))
  by_cases h : d = 2
  · subst h
    rw [← start_letter hm a]
    have m : MeasurableSet (Bs ∩ Dz ⁻¹' (E ∩ at0 (lt 2)) ∩ at0 a) :=
      (measurableSet_Bs.inter (measurable_Dz hm)).inter (meas_at0 a)
    rw [← (mp_zsh nu_mem (-1)).measureReal_preimage m.nullMeasurableSet]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have hN := noTri_of_mem_Xs hx
    simp only [Set.mem_inter_iff,mem_preimage,at0,Set.mem_ofPred_eq,zsh_apply,zero_add]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      have q := dig_eq_two_iff.1 h2
      have q' : x (-1) = x 0 := by
        rcases st_cases x with z | z
        · exact z.2
        · rw [z.1] at q; norm_num at q
      have b := isRS_hd hN
      have e : DD x = Dz (zsh (-1) x) := by rw [DD,hd,q]
      rw [hd,q] at b
      exact ⟨⟨mem_Bs_iff.2 b,e ▸ h3,by rw [← e,(dig_spec hx).2,h2]⟩,q'.trans h1⟩
    · rintro ⟨⟨h1,h2,h3⟩,h4⟩
      have b : x (-1) = x 0 := by
        have z : Dz (zsh (-1) x) 0 = true := h3
        rw [Dz_zero,decide_eq_true_iff] at z
        simpa [zsh_apply] using z
      have q : st x = -1 := by simp [st,b]
      have e : DD x = Dz (zsh (-1) x) := by rw [DD,hd,q]
      exact ⟨⟨b ▸ h4,dig_eq_two_iff.2 q⟩,e ▸ h2⟩
  · rw [← start_letter hm a]
    refine measureReal_congr ?_
    filter_upwards [ae_Xs nu_mem] with x hx
    have s := dig_spec hx
    have e (b : x ∈ Bs) : DD x = Dz x := DZ.DD_of_isRS (mem_Bs_iff.1 b)
    simp only [Set.mem_inter_iff,mem_preimage,at0,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      have b := s.1.1 (h2 ▸ h)
      exact ⟨⟨b,e b ▸ h3,by rw [← e b,s.2,h2]⟩,h1⟩
    · rintro ⟨⟨b,h2,h3⟩,h4⟩
      refine ⟨⟨h4,?_⟩,(e b).symm ▸ h2⟩
      have q := s.2
      rw [e b,h3] at q
      have r := s.1.2 b
      exact lt_inj _ _ h q r

lemma split_digit (F : Set (ℤ → Bool)) : nu.real F = ∑ d : Fin 3, nu.real (F ∩ {x | dig x = d}) := by
  have h := sum_measureReal_preimage_singleton (μ := nu.restrict F) Finset.univ (f := dig)
    fun d _ => measurable_dig (measurableSet_singleton d)
  rw [Finset.coe_univ,preimage_univ,measureReal_restrict_apply MeasurableSet.univ,univ_inter] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [measureReal_restrict_apply (measurable_dig (measurableSet_singleton d)),inter_comm]
  rfl

lemma split_letter (F : Set (ℤ → Bool)) : nu.real F = nu.real (F ∩ at0 false)+nu.real (F ∩ at0 true) := by
  rw [← measureReal_inter_add_sdiff (meas_at0 false)]
  congr 2
  ext x
  simp [Set.mem_sdiff,at0]

/-- **Lemma 2.1(d)**: colour and derived point. -/
theorem change (hE : MeasurableSet E) (a : Bool) : nu.real (at0 a ∩ DD ⁻¹' E) =
    1/3*nu.real E+1/3*nu.real (E ∩ at0 true) := by
  rw [split_digit,Fin.sum_univ_three]
  have r (d : Fin 3) : at0 a ∩ DD ⁻¹' E ∩ {x | dig x = d} = at0 a ∩ {x | dig x = d} ∩ DD ⁻¹' E :=
    inter_right_comm _ _ _
  rw [r,r,r,digit_law hE,digit_law hE,digit_law hE,split_letter E]
  have e0 : lt 0 = false := rfl
  have e1 : lt 1 = true := rfl
  have e2 : lt 2 = true := rfl
  rw [e0,e1,e2]; ring

/-- The law μ′ of the derived point. -/
noncomputable def np : Law := nu.map DD
instance : IsProbabilityMeasure np := by unfold np; infer_instance

/-- μ′ = (2 x₀/3)·μ: weight 2/3 on the letter 1 and 4/3 on the letter 2. -/
theorem np_apply (hE : MeasurableSet E) : np.real E = 2/3*nu.real E+2/3*nu.real (E ∩ at0 true) := by
  have h := split_letter (DD ⁻¹' E)
  rw [inter_comm _ (at0 false),inter_comm _ (at0 true),change hE,change hE] at h
  rw [np,map_measureReal_apply measurable_DD hE,h]; ring

/-- μ′ is invariant under the derivative. -/
theorem np_mp : MeasurePreserving DD np np := by
  refine ⟨measurable_DD,Measure.ext fun E hE => ?_⟩
  have h : (np.map DD).real E = np.real E := by
    have h := split_letter (DD ⁻¹' E)
    rw [inter_comm _ (at0 false),change hE] at h
    have k := change hE true
    rw [inter_comm] at k
    rw [map_measureReal_apply measurable_DD hE,np_apply (measurable_DD hE),np_apply hE,h,k]
    ring
  have : IsProbabilityMeasure (np.map DD) := inferInstance
  exact (measureReal_eq_measureReal_iff).1 h

/-- The same null sets. -/
lemma np_null (hE : MeasurableSet E) : np E = 0 ↔ nu E = 0 := by
  rw [← measureReal_eq_zero_iff,← measureReal_eq_zero_iff,np_apply hE]
  have a : 0 ≤ nu.real E := measureReal_nonneg
  have b : 0 ≤ nu.real (E ∩ at0 true) := measureReal_nonneg
  have c : nu.real (E ∩ at0 true) ≤ nu.real E := measureReal_mono inter_subset_left
  constructor <;> intro h <;> linarith

lemma np_ae {p : (ℤ → Bool) → Prop} (hp : MeasurableSet {x | p x}) : (∀ᵐ x ∂np, p x) ↔ ∀ᵐ x ∂nu, p x :=
  np_null hp.compl

/-- The letter reached by a list of digits. -/
def top : ∀ n, Bool → (Fin n → Fin 3) → Bool
  | 0, a, _ => a
  | n+1, _, z => top n (lt (z 0)) (Fin.tail z)

/-- The points with given letter and digits. -/
def cell (n : ℕ) (a : Bool) (z : Fin n → Fin 3) : Set (ℤ → Bool) := at0 a ∩ {x | addr n x = z}
lemma meas_cell (n : ℕ) (a : Bool) (z : Fin n → Fin 3) : MeasurableSet (cell n a z) :=
  (meas_at0 a).inter (measurableSet_addr n z)

/-- **Independence of the digits.** -/
theorem cell_law (hE : MeasurableSet E) (n : ℕ) (a : Bool) (z : Fin n → Fin 3) :
    nu.real (cell n a z ∩ DD^[n] ⁻¹' E) = (1/3)^n*nu.real (E ∩ at0 (top n a z)) := by
  induction n generalizing a with
  | zero =>
    have e : cell 0 a z = at0 a := by
      ext x; simp only [cell,Set.mem_inter_iff,Set.mem_ofPred_eq,Subsingleton.elim (addr 0 x) z,and_true]
    rw [e,inter_comm]; simp [top]
  | succ n ih =>
    have m : MeasurableSet ({x | addr n x = Fin.tail z} ∩ DD^[n] ⁻¹' E) :=
      (measurableSet_addr n _).inter ((measurable_DD.iterate n) hE)
    have e : cell (n+1) a z ∩ DD^[n+1] ⁻¹' E =
        at0 a ∩ {x | dig x = z 0} ∩ DD ⁻¹' ({x | addr n x = Fin.tail z} ∩ DD^[n] ⁻¹' E) := by
      ext x
      have k : addr (n+1) x = z ↔ dig x = z 0 ∧ addr n (DD x) = Fin.tail z := by
        rw [addr_succ]
        nth_rw 1 [← Fin.cons_self_tail z]
        exact Fin.cons_inj
      simp only [cell,Set.mem_inter_iff,Set.mem_ofPred_eq,mem_preimage,k,Function.iterate_succ_apply]
      tauto
    have e' : {x | addr n x = Fin.tail z} ∩ DD^[n] ⁻¹' E ∩ at0 (lt (z 0)) =
        cell n (lt (z 0)) (Fin.tail z) ∩ DD^[n] ⁻¹' E := by
      rw [cell,inter_comm (at0 _),inter_right_comm]
    rw [e,digit_law m,e',ih,top,pow_succ]; ring

/-- Every cell has mass 1/(2·3^n). -/
theorem cell_mass (n : ℕ) (a : Bool) (z : Fin n → Fin 3) : nu.real (cell n a z) = 1/(2*3^n) := by
  have h := cell_law MeasurableSet.univ n a z
  have q (b : Bool) : nu.real (at0 b) = 1/2 := by
    have k := change (E := univ) MeasurableSet.univ
    have u : nu.real (univ : Set (ℤ → Bool)) = 1 := probReal_univ
    simp only [preimage_univ,inter_univ,univ_inter,u] at k
    have := k true
    rw [k b]; linarith
  rw [preimage_univ,inter_univ,univ_inter,q] at h
  rw [h,one_div_pow]; field_simp

/-- An event kept by the derivative is independent of every cell. -/
lemma cell_indep (hA : MeasurableSet A) (inv : DD ⁻¹' A = A) (n : ℕ) (a : Bool) (z : Fin n → Fin 3) :
    nu.real (A ∩ cell n a z) = nu.real A*nu.real (cell n a z) := by
  have q (b : Bool) : nu.real (A ∩ at0 b) = nu.real A/2 := by
    have h := change hA false
    have k := change hA true
    have s := split_letter A
    rw [inv,inter_comm] at h k
    cases b <;> linarith
  have i : DD^[n] ⁻¹' A = A := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ',preimage_comp,inv,ih fun i => z i.castSucc]
  have h := cell_law hA n a z
  rw [i,q,inter_comm] at h
  rw [h,cell_mass,one_div_pow]; field_simp

/-- **The cells generate**: every event is within ε of a union of cells. -/
theorem cell_approx (hF : MeasurableSet F) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∃ T : Finset (Bool × (Fin n → Fin 3)),
      nu.real (symmDiff F (⋃ t ∈ T, cell n t.1 t.2)) ≤ ε := by
  classical
  obtain ⟨G,R,hG,hd,hw⟩ := exists_window (μ := nu) hF (half_pos hε)
  obtain ⟨n,hn⟩ := ((tendsto_short nu_mem R).eventually_lt_const (half_pos hε)).exists
  let P : Bool × (Fin n → Fin 3) → Prop := fun t => ∃ x ∈ Xs, x ∈ G ∧ x ∉ Short n R ∧ x ∈ cell n t.1 t.2
  refine ⟨n,Finset.univ.filter P,?_⟩
  have key : ∀ x ∈ Xs, x ∉ Short n R → (x ∈ G ↔ x ∈ ⋃ t ∈ Finset.univ.filter P, cell n t.1 t.2) := by
    intro x hx hs
    simp only [mem_iUnion,Finset.mem_filter,Finset.mem_univ,true_and,exists_prop]
    constructor
    · exact fun h => ⟨(x 0,addr n x),⟨x,hx,h,hs,rfl,rfl⟩,rfl,rfl⟩
    · rintro ⟨t,⟨y,hy,yG,ys,y1,y2⟩,h1,h2⟩
      refine (hw y x fun z hz => ?_).1 yG
      obtain ⟨e1,e2,e3⟩ := addr_eq n hy hx (y2.trans h2.symm)
      simp only [Short,Set.mem_ofPred_eq,not_or,not_lt] at ys
      rw [abs_lt] at hz
      have := e3 z (by omega) (by omega)
      have y1 : y 0 = t.1 := y1
      have h1 : x 0 = t.1 := h1
      rw [y1,h1] at this
      exact Bool.xor_left_inj.1 this
  calc _ ≤ nu.real (symmDiff F G ∪ Short n R) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [ae_Xs nu_mem] with x hx h
        by_cases hs : x ∈ Short n R
        · exact Or.inr hs
        · left
          have k := key x hx hs
          rcases h with h | h
          · exact Or.inl ⟨h.1,fun g => h.2 (k.1 g)⟩
          · exact Or.inr ⟨k.2 h.1,h.2⟩
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

lemma cells_disjoint (n : ℕ) : Pairwise fun s t : Bool × (Fin n → Fin 3) =>
    Disjoint (cell n s.1 s.2) (cell n t.1 t.2) := by
  intro s t h
  rw [Set.disjoint_left]
  rintro x ⟨a,b⟩ ⟨c,d⟩
  exact h (Prod.ext (Eq.trans (Eq.symm a) c) (Eq.trans (Eq.symm b) d))

/-- **The derivative is ergodic for μ′.** -/
theorem np_ergodic : Ergodic DD np := by
  refine .of_preimage_eq np_mp fun A hA inv => ?_
  have ind : nu.real A = nu.real A*nu.real A := by
    have a0 : 0 ≤ nu.real A := measureReal_nonneg
    have a1 : nu.real A ≤ 1 := measureReal_le_one
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    obtain ⟨n,T,h⟩ := cell_approx hA (half_pos hε)
    set D := ⋃ t ∈ T, cell n t.1 t.2
    have dj : (T : Set (Bool × (Fin n → Fin 3))).PairwiseDisjoint fun t => cell n t.1 t.2 :=
      fun s _ t _ h => cells_disjoint n h
    have e1 : nu.real D = ∑ t ∈ T, nu.real (cell n t.1 t.2) :=
      measureReal_biUnion_finset dj fun t _ => meas_cell n _ _
    have e2 : nu.real (A ∩ D) = ∑ t ∈ T, nu.real (A ∩ cell n t.1 t.2) := by
      rw [show A ∩ D = ⋃ t ∈ T, A ∩ cell n t.1 t.2 from inter_iUnion₂ _ _]
      exact measureReal_biUnion_finset (fun s hs t ht h => (dj hs ht h).mono inter_subset_right
        inter_subset_right) fun t _ => hA.inter (meas_cell n _ _)
    have e3 : nu.real (A ∩ D) = nu.real A*nu.real D := by
      rw [e1,e2,Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => cell_indep hA inv n _ _
    have mD : MeasurableSet D := T.measurableSet_biUnion fun t _ => meas_cell n _ _
    have b1 : |nu.real A-nu.real (A ∩ D)| ≤ ε/2 := by
      have s := measureReal_inter_add_sdiff (μ := nu) (s := A) mD
      have k : nu.real (A \ D) ≤ nu.real (symmDiff A D) :=
        measureReal_mono (fun x hx => Or.inl hx) (measure_ne_top _ _)
      rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := nu) (s := A \ D)]
    have b2 : |nu.real D-nu.real A| ≤ ε/2 := by
      have s := measureReal_inter_add_sdiff (μ := nu) (s := A) mD
      have s' := measureReal_inter_add_sdiff (μ := nu) (s := D) hA (measure_ne_top _ _)
      rw [inter_comm] at s'
      have k : nu.real (A \ D) ≤ nu.real (symmDiff A D) :=
        measureReal_mono (fun x hx => Or.inl hx) (measure_ne_top _ _)
      have k' : nu.real (D \ A) ≤ nu.real (symmDiff A D) :=
        measureReal_mono (fun x hx => Or.inr hx) (measure_ne_top _ _)
      rw [abs_le]
      constructor <;> linarith [measureReal_nonneg (μ := nu) (s := A \ D),
        measureReal_nonneg (μ := nu) (s := D \ A)]
    have b3 : |nu.real A*nu.real D-nu.real A*nu.real A| ≤ ε/2 := by
      rw [← mul_sub,abs_mul,abs_of_nonneg a0]
      exact (mul_le_of_le_one_left (abs_nonneg _) a1).trans b2
    rw [e3] at b1
    have := abs_sub_le (nu.real A) (nu.real A*nu.real D) (nu.real A*nu.real A)
    linarith
  rw [eventuallyEmptyOrUniv_iff']
  have z : nu.real A = 0 ∨ nu.real A = 1 := by
    have : nu.real A*(1-nu.real A) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases z with h | h
  · left; exact ae_eq_empty.2 ((np_null hA).2 ((measureReal_eq_zero_iff).1 h))
  · right
    refine ae_eq_univ.2 ((np_null hA.compl).2 ((measureReal_eq_zero_iff).1 ?_))
    rw [probReal_compl_eq_one_sub hA,h,sub_self]
end Kol.Dk
#print axioms Kol.Dk.np_ergodic
#print axioms Kol.Dk.cell_law
