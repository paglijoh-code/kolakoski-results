import EbTen
import DkBack

/-! equal-types-phases, Section 6: the inequality 2β₂(ν) < 1/2 + 𝔟 of Theorem 10(a) is strict.
A colour of the component that changes at every derivative cannot exist, because the derivative
moves independent digits. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
open Kol.Dk (at0 cell np np_ac)
variable {ξ η θ : Law} {Q R : Law → Prop} {A : Set (ℤ → Bool)}

lemma inter_ae {B C : Set (ℤ → Bool)} (D : Set (ℤ → Bool)) (h : B =ᵐ[nu] C) :
    nu.real (D ∩ B) = nu.real (D ∩ C) :=
  measureReal_congr (eventuallyEqSet_iff.2 ((eventuallyEqSet_iff.1 h).mono fun _ e => and_congr Iff.rfl e))

/-- No event is exchanged with its complement by the derivative. -/
theorem no_swap (hA : MeasurableSet A) (inv : DD ⁻¹' A =ᵐ[nu] (Aᶜ : Set (ℤ → Bool))) : False := by
  have mD : Measurable DD := measurable_DD
  have q : MeasureTheory.QuasiMeasurePreserving DD nu nu := ⟨mD.aemeasurable,np_ac⟩
  have inv' : DD ⁻¹' Aᶜ =ᵐ[nu] A := by
    have := inv.compl
    rwa [compl_compl,← preimage_compl] at this
  have h1 : nu.real (at0 true ∩ DD ⁻¹' A) = nu.real (at0 true)-nu.real (A ∩ at0 true) := by
    rw [inter_ae _ inv]
    have s := measureReal_inter_add_sdiff (μ := nu) (s := at0 true) hA
    rw [Set.sdiff_eq,inter_comm (at0 true) A] at s
    linarith
  have h0 : nu.real (at0 false ∩ DD ⁻¹' A) = nu.real (at0 false)-nu.real (A ∩ at0 false) := by
    rw [inter_ae _ inv]
    have s := measureReal_inter_add_sdiff (μ := nu) (s := at0 false) hA
    rw [Set.sdiff_eq,inter_comm (at0 false) A] at s
    linarith
  have c1 := Dk.change hA true
  have c0 := Dk.change hA false
  have s := Dk.split_letter A
  have t1 : nu.real (at0 true) = 1/2 := by
    have := Dk.cell_mass 0 true Fin.elim0
    have e : cell 0 true Fin.elim0 = at0 true := by
      ext x; exact ⟨fun h => h.1,fun h => ⟨h,Subsingleton.elim _ _⟩⟩
    rw [e] at this; rw [this]; norm_num
  have t0 : nu.real (at0 false) = 1/2 := by
    have := Dk.cell_mass 0 false Fin.elim0
    have e : cell 0 false Fin.elim0 = at0 false := by
      ext x; exact ⟨fun h => h.1,fun h => ⟨h,Subsingleton.elim _ _⟩⟩
    rw [e] at this; rw [this]; norm_num
  have a1 : nu.real (A ∩ at0 true) = 1/4 := by linarith
  have a0 : nu.real (A ∩ at0 false) = 1/4 := by linarith
  have aA : nu.real A = 1/2 := by linarith
  have ab : ∀ b, nu.real (A ∩ at0 b) = 1/4 := fun b => by cases b; exacts [a0,a1]
  have cb : ∀ b, nu.real (Aᶜ ∩ at0 b) = 1/4 := fun b => by
    have s := measureReal_inter_add_sdiff (μ := nu) (s := at0 b) hA
    rw [Set.sdiff_eq,inter_comm (at0 b) A,inter_comm (at0 b) Aᶜ,ab] at s
    have : nu.real (at0 b) = 1/2 := by cases b; exacts [t0,t1]
    linarith
  have it : ∀ n : ℕ, (DD^[n] ⁻¹' A =ᵐ[nu] A) ∨ (DD^[n] ⁻¹' Aᶜ =ᵐ[nu] A) := by
    intro n
    induction n with
    | zero => exact .inl (eventuallyEqSet_iff.2 (.of_forall fun _ => Iff.rfl))
    | succ n ih =>
      have qn : MeasureTheory.QuasiMeasurePreserving DD^[n] nu nu := q.iterate n
      rcases ih with h | h
      · refine .inr ?_
        rw [Function.iterate_succ',preimage_comp]
        exact (qn.preimage_ae_eq inv').trans h
      · refine .inl ?_
        rw [Function.iterate_succ',preimage_comp]
        exact (qn.preimage_ae_eq inv).trans h
  have ind : ∀ n a z, nu.real (A ∩ cell n a z) = 1/2*nu.real (cell n a z) := by
    intro n a z
    rw [inter_comm,Dk.cell_mass]
    rcases it n with h | h
    · rw [← inter_ae _ h,Dk.cell_law hA,ab,one_div_pow]
      field_simp; norm_num
    · rw [← inter_ae _ h,Dk.cell_law hA.compl,cb,one_div_pow]
      field_simp; norm_num
  obtain ⟨n,T,h⟩ := Dk.cell_approx hA (show (0:ℝ) < 1/10 by norm_num)
  set D := ⋃ t ∈ T, cell n t.1 t.2
  have dj : (T : Set (Bool × (Fin n → Fin 3))).PairwiseDisjoint fun t => cell n t.1 t.2 :=
    fun s _ t _ h => Dk.cells_disjoint n h
  have mD : MeasurableSet D := T.measurableSet_biUnion fun t _ => Dk.meas_cell n _ _
  have e1 : nu.real D = ∑ t ∈ T, nu.real (cell n t.1 t.2) :=
    measureReal_biUnion_finset dj fun t _ => Dk.meas_cell n _ _
  have e2 : nu.real (A ∩ D) = ∑ t ∈ T, nu.real (A ∩ cell n t.1 t.2) := by
    rw [show A ∩ D = ⋃ t ∈ T, A ∩ cell n t.1 t.2 from inter_iUnion₂ _ _]
    exact measureReal_biUnion_finset (fun s hs t ht h => (dj hs ht h).mono inter_subset_right
      inter_subset_right) fun t _ => hA.inter (Dk.meas_cell n _ _)
  have e3 : nu.real (A ∩ D) = 1/2*nu.real D := by
    rw [e1,e2,Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => ind n _ _
  have s1 := measureReal_inter_add_sdiff (μ := nu) (s := A) mD
  have s2 := measureReal_inter_add_sdiff (μ := nu) (s := D) hA (measure_ne_top _ _)
  rw [inter_comm] at s2
  have k1 : nu.real (A \ D) ≤ nu.real (symmDiff A D) :=
    measureReal_mono (fun x hx => Or.inl hx) (measure_ne_top _ _)
  have k2 : nu.real (D \ A) ≤ nu.real (symmDiff A D) :=
    measureReal_mono (fun x hx => Or.inr hx) (measure_ne_top _ _)
  linarith

/-- A property of the derived law holds at the derivative. -/
lemma dd_ae (h : ξ ∈ MX) {p : (ℤ → Bool) → Prop} (m : MeasurableSet {y | p y}) (a : ∀ᵐ y ∂Palm ξ, p y) :
    ∀ᵐ x ∂ξ, p (DD x) := by
  have b := (base_ae h).1 ((palm_ae m).1 a)
  filter_upwards [ae_all_zsh h b,ae_Xs h] with x c hx
  exact c (st x) (mem_Bs_iff.2 (isRS_hd (noTri_of_mem_Xs hx)))

/-- The component of the derivative is the derivative of the component. -/
lemma kp_dd {S : Set Law} (hS : MeasurableSet S) : ∀ᵐ x ∂nu, (Kp (DD x) ∈ S ↔ Palm (Kp x) ∈ S) := by
  have m1 : MeasurableSet {x | Kp (DD x) ∈ S} := (measurable_Kp.comp measurable_DD) hS
  have m2 : MeasurableSet {x | Palm (Kp x) ∈ S} := (measurable_Palm.comp measurable_Kp) hS
  refine Dk.ae_comp (m1.iff m2) ?_
  have k := kp_palm (p := fun η => ∀ᵐ x ∂η, Kp x = η) Dk.kp_self
  filter_upwards [kp_good,Dk.kp_self,k] with ω g a b
  have c := dd_ae (p := fun y => (Kp y ∈ S ↔ Palm (Kp ω) ∈ S)) g.1
    ((measurable_Kp hS).iff (.const _)) (b.mono fun y e => by rw [e])
  filter_upwards [a,c] with x e f
  rw [e]; exact f

/-- **Theorem 10(a)**, the strict inequality. -/
theorem ten_a_strict (hn : ¬ Ergodic (zsh 1) nu) : 2*beta 2 nu < 1/2+bal := by
  refine (ten_a_weak hn).lt_of_ne fun e => ?_
  have t := ten_a_two hn
  have g0 : ms Ge = 0 := by
    have := ms_nonneg Ge
    have c : (0:ℝ) < 1-1.5234/1.4766/2 := by norm_num
    nlinarith
  have z0 : ms Ze = 0 := by
    have a := z_le hn; rw [g0] at a; linarith [ms_nonneg Ze]
  obtain ⟨a,b,-,-⟩ := six_three hn
  rw [beta_two] at e
  have s := ms_split Me mg_I
  change ms Me = _+ms Ze at s
  have u := ms_split (fun θ => TypeT θ ∧ Ck θ 2) mg_M
  have v : ms (fun θ => (TypeT θ ∧ Ck θ 2) ∧ Me θ) = ms fun θ => Me θ ∧ Ck θ 2 :=
    ms_congr (.of_forall fun ω => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.1,h.2⟩,h.1⟩⟩)
  have w0 : ms (fun θ => (TypeT θ ∧ Ck θ 2) ∧ ¬ Me θ) = 0 := by rw [v] at u; linarith
  have mTI : Mg fun θ => TypeT θ ∧ Ck θ 2 := mg_T.and mg_I
  have nul : ∀ {Q : Law → Prop}, Mg Q → ms Q = 0 → ∀ᵐ ω ∂nu, ¬ Q (Palm (Palm (Kp ω))) := fun {Q} m h => by
    rw [← ms_palm m] at h
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h)
  have n1 := nul mg_Z z0
  have n2 := nul (mTI.and mg_M.not) w0
  have mR : Mg fun θ => ¬ (¬ TypeP θ ∧ ¬ (TypeT θ ∧ Ck θ 2)) := (mg_P.not.and mTI.not).not
  have fl : ∀ᵐ ω ∂nu, ((¬ (¬ TypeP (Palm (Kp ω)) ∧ ¬ (TypeT (Palm (Kp ω)) ∧ Ck (Palm (Kp ω)) 2))) ↔
      ¬ ¬ (¬ TypeP (Palm (Palm (Kp ω))) ∧ ¬ (TypeT (Palm (Palm (Kp ω))) ∧ Ck (Palm (Palm (Kp ω))) 2))) := by
    filter_upwards [steps hn,theorem_a hn,n1,n2,kp_good] with ω st ar n1 n2 g0
    have g := g0.palm
    have a : Arrow (Palm (Palm (Kp ω))) (Palm (Kp ω)) := ar 1
    generalize Palm (Kp ω) = ξ at *
    obtain ⟨-,s2,s3,-⟩ := st
    rcases a with ⟨p,b⟩ | ⟨p,b⟩ | ⟨p,b⟩ | ⟨p,b⟩
    · have x : ¬ Cob ξ neg := b.elim (fun h => h.1) fun h => h.1
      exact iff_of_false (fun h => h ⟨fun h => x h.1,fun h => x h.1.1⟩) fun h => h fun q => q.1 p
    · exact iff_of_true (fun q => q.1 b) (not_not.2 ⟨fun h => p.1 h.1,fun h => p.1 h.1.1⟩)
    · exact iff_of_true (fun q => q.2 (s3 p)) (not_not.2 ⟨fun h => p.1 h.1,fun h => p.1 h.1.1⟩)
    · by_cases i : Ck (Palm ξ) 2
      · have m := s2.2 (not_not.1 fun m => n2 ⟨⟨p,i⟩,m⟩)
        exact iff_of_false (fun h => h ⟨fun q => q.2.1 m.1.2.1,fun q => m.2 q.2⟩) fun h => h fun q => q.2 ⟨p,i⟩
      · refine iff_of_true ?_ (not_not.2 ⟨fun h => h.2.1 p.2.1,fun t => i t.2⟩)
        rcases lift_T g p with u | u
        · exact fun q => q.1 u.1
        · exact fun q => q.2 ⟨u.1,by_contra fun c => n1 ⟨s2.1 ⟨u.1,c⟩,i⟩⟩
  obtain ⟨S,mS,hS⟩ := mR
  have m2 : MeasurableSet (Palm ⁻¹' S) := measurable_Palm mS
  refine no_swap (A := {x | Palm (Kp x) ∈ S}) (measurable_Kp m2) (eventuallyEqSet_iff.2 ?_)
  filter_upwards [kp_dd m2,fl,kp_good] with x a b g
  have c := hS _ g.palm
  have d := hS _ g.palm.palm
  change Palm (Kp (DD x)) ∈ S ↔ ¬ Palm (Kp x) ∈ S
  rw [show (Palm (Kp (DD x)) ∈ S ↔ Palm (Palm (Kp x)) ∈ S) from a,← c,← d]
  tauto

/-- **The end of the proof of (c)**: a lower bound e for the mean run length gives a sharper bound. -/
theorem ten_c_general (hn : ¬ Ergodic (zsh 1) nu) {e : ℝ} (he : 0 < e) (h : ∀ᵐ ω ∂nu, e ≤ mb (Kp ω)) :
    beta 2 nu < 1/4+1/(4+4*(e/3)) := by
  have a := (masses hn).2.2.1
  have w : sig (fA false) = 2/3*Ex (fun η => fA false η*mb η) := ex_weight (nice_A false).1
  have l : Ex (fun η => e*fA false η) ≤ Ex fun η => fA false η*mb η :=
    ex_mono ((Nice.con e).mul (nice_A _)) ((nice_A _).mul nice_mb) (by
      filter_upwards [h,kp_good] with ω h g
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h (nonneg_A g _))
  rw [ex_mulc,a] at l
  have x := ten_a_one hn
  have y := ten_a_strict hn
  have z := ms_nonneg Ge
  rw [ms_A,w] at x
  have p : 0 < 4+4*(e/3) := by positivity
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ p]
  nlinarith

/-- **Theorem 10(c)**, last part: if both letters have the frequency 1/2 almost surely, β₂ < 5/12. -/
theorem ten_c_half (hn : ¬ Ergodic (zsh 1) nu) (h : ∀ᵐ ω ∂nu, freq (Kp ω) = 1/2) : beta 2 nu < 5/12 := by
  refine (ten_c_general hn (e := 3/2) (by norm_num) (h.mono fun ω a => ?_)).trans_eq (by norm_num)
  unfold mb; rw [a]; norm_num

#print axioms ten_a_strict
#print axioms ten_c_general
#print axioms ten_c_half
end Kol.Eb
