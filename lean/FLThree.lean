import FLMass

/-! free-levels: Lemma 3 and Theorem A(a).

If Dekking's law is not ergodic, almost no component has a repeated lift of type 0, and the types
of consecutive derivatives of a component follow the arrows P → A1, A2; A2 → P; A1 → T; T → P, T. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η : Law}

/-- The points of the laws of type 0. -/
def Zo : Set (ℤ → Bool) := (Dc neg ∪ (Dc (chi false) ∪ Dc (chi true)))ᶜ

lemma measurableSet_Zo : MeasurableSet Zo :=
  ((measurableSet_Dc measurable_neg).union ((measurableSet_Dc (measurable_chi _)).union
    (measurableSet_Dc (measurable_chi _)))).compl

lemma zo_iff (h : Gd η) : Type0 η ↔ η Zoᶜ = 0 := by
  have := MX.prob h.1
  unfold Zo Type0
  rw [compl_compl,measure_union_null_iff,measure_union_null_iff,dc_iff measurable_neg h.2,
    dc_iff (measurable_chi _) h.2,dc_iff (measurable_chi _) h.2]
  simp only [not_not]

lemma zo_zero (h : Gd η) (n : ¬ Type0 η) : η Zo = 0 := by
  have := MX.prob h.1
  have c : Cob η neg ∨ Cob η (chi false) ∨ Cob η (chi true) := by
    by_contra! g; exact n g
  rcases c with c | c | c
  · exact measure_mono_null (compl_subset_compl.2 subset_union_left) (dc_one h.2 c)
  · exact measure_mono_null (compl_subset_compl.2 (subset_union_left.trans subset_union_right))
      (dc_one h.2 c)
  · exact measure_mono_null (compl_subset_compl.2 (subset_union_right.trans subset_union_right))
      (dc_one h.2 c)

lemma type0_cpl : Type0 (η.map cpl) ↔ Type0 η := by
  unfold Type0
  rw [cpl_neg,cpl_chi,cpl_chi]
  exact and_congr_right fun _ => and_comm

/-- A lift of a law of type 0 has type 0. -/
lemma type0_lift (h : Gd ξ) (t : Type0 (Palm ξ)) : Type0 ξ := by
  have q : ¬ QQ (Palm ξ) := fun a => t.2.1 a.cob
  refine ⟨fun a => ?_,fun a => q ((one_a_chi h.1 h.2 t.1 _).1 a),
    fun a => q ((one_a_chi h.1 h.2 t.1 _).1 a)⟩
  rcases (one_a_neg h.1 h.2 t.1).1 a with b | b
  exacts [t.2.1 b,t.2.2 b]

/-- Type 0 has mass zero when Dekking's law is not ergodic. -/
theorem no_type0 (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, ¬ Type0 (Kp ω) := by
  classical
  let T : Set Law := {η | η Zoᶜ = 0}
  have mT : MeasurableSet T := Measure.measurable_coe measurableSet_Zo.compl
    (measurableSet_singleton 0)
  let Φ : Law → ℝ := T.indicator 1
  have mΦ : Measurable Φ := measurable_one.indicator mT
  have val : ∀ η, Gd η → Φ η = if Type0 η then 1 else 0 := fun η h => by
    by_cases t : Type0 η
    · have : η ∈ T := (zo_iff h).1 t
      simp [Φ,this,t]
    · have : η ∉ T := fun a => t ((zo_iff h).2 a)
      simp [Φ,this,t]
  have bd : ∀ η, Gd η → |Φ η| ≤ 1 := fun η h => by rw [val η h]; split_ifs <;> simp
  have e := ex_sym mΦ bd fun η h => by rw [val _ h.cpl,val _ h]; simp only [type0_cpl]
  have step : ∀ᵐ ω ∂nu, Type0 (Kp ω) → Type0 (Palm (Kp ω)) := by
    have i1 := ex_int (Φ := fun η => Φ (Palm η)) (mΦ.comp measurable_Palm)
      fun η h => bd _ h.palm
    have i2 := ex_int mΦ bd
    have le : (fun ω => Φ (Palm (Kp ω))) ≤ᵐ[nu] fun ω => Φ (Kp ω) := by
      filter_upwards [kp_good] with ω h
      rw [val _ h,val _ h.palm]
      by_cases t : Type0 (Palm (Kp ω))
      · simp [t,type0_lift h t]
      · simp only [t,ite_false]; split_ifs <;> simp
    filter_upwards [(integral_eq_iff_of_ae_le i1 i2 le).1 e,kp_good] with ω a h t
    by_contra n
    rw [val _ h,val _ h.palm] at a
    simp [t,n] at a
  have all : ∀ᵐ ω ∂nu, ∀ i, Type0 (Palm^[i] (Kp ω)) → Type0 (Palm (Palm^[i] (Kp ω))) :=
    ae_all_iff.2 fun i => kp_iter (p := fun η => Type0 η → Type0 (Palm η)) step i
  filter_upwards [all,kp_good] with ω a h t
  have g : ∀ i, Type0 (Palm^[i] (Kp ω)) := fun i => by
    induction i with
    | zero => exact t
    | succ i ih => rw [Function.iterate_succ_apply']; exact a i ih
  refine hn (lemma1_5 h.1 h.2 fun j => ?_).2
  refine (lemma1_3 (h.iter j).1 (h.iter j).2).2 fun l => ?_
  have := g (j+1)
  rw [Function.iterate_succ_apply'] at this
  exact this.1 (locked_iff.1 l)

lemma nu_Zo (hn : ¬ Ergodic (zsh 1) nu) : nu Zo = 0 := by
  have a : nu.bind (cK nu) Zo = nu Zo := by rw [bind_cK]
  rw [← a,Measure.bind_apply measurableSet_Zo (cK nu).aemeasurable,
    lintegral_eq_zero_iff ((cK nu).measurable_coe measurableSet_Zo)]
  filter_upwards [no_type0 hn,kp_good] with ω a h using zo_zero h a

/-- No repeated lift of the law or of its exchange has type 0. -/
def Clean (η : Law) : Prop :=
  ∀ k ξ, Gd ξ → (Palm^[k] ξ = η ∨ Palm^[k] ξ = η.map cpl) → ¬ Type0 ξ

/-- **Lemma 3.** -/
theorem lemma_three (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, Clean (Kp ω) := by
  have z := nu_Zo hn
  have mc : Measurable cpl := measurable_cpl'
  have d := fun k => dn_iter measurableSet_Zo k
  have a : ∀ᵐ ω ∂nu, ∀ k, Kp ω (dn^[k] Zo) = 0 :=
    ae_all_iff.2 fun k => kp_null (d k).1 ((d k).2.1 z)
  have b : ∀ᵐ ω ∂nu, ∀ k, (Kp ω).map cpl (dn^[k] Zo) = 0 := ae_all_iff.2 fun k => by
    have n : nu (cpl ⁻¹' dn^[k] Zo) = 0 := by
      rw [← Measure.map_apply mc (d k).1,nu_cpl]; exact (d k).2.1 z
    filter_upwards [kp_null (mc (d k).1) n] with ω h
    rwa [Measure.map_apply mc (d k).1]
  filter_upwards [a,b] with ω a b k ξ h e t
  have c := (d k).2.2 ξ h.1 ((zo_iff h).1 t)
  have := MX.prob (MX.iterate_palm h.1 k)
  have o := measure_add_measure_compl (μ := Palm^[k] ξ) (d k).1
  have y : Palm^[k] ξ (dn^[k] Zo) = 0 := by
    rcases e with e | e
    · rw [e]; exact a k
    · rw [e]; exact b k
  rw [y,c,add_zero,measure_univ] at o
  exact zero_ne_one o

/-- The arrows of Theorem A: from the derivative to the law. -/
def Arrow (a b : Law) : Prop :=
  (TypeP a ∧ (TypeA false b ∨ TypeA true b)) ∨ (TypeA true a ∧ TypeP b) ∨
    (TypeA false a ∧ TypeT b) ∨ (TypeT a ∧ (TypeP b ∨ TypeT b))

theorem arrow_of_clean (h : Gd ξ) (c : Clean (Palm ξ)) : Arrow (Palm ξ) ξ := by
  have n1 : ¬ Type0 ξ := c 1 ξ h (.inl rfl)
  have n0 : ¬ Type0 (Palm ξ) := c 0 _ h.palm (.inl rfl)
  rcases types (Palm ξ) with t | t | t | t | t
  · exact absurd t n0
  · right; right; left
    refine ⟨t,?_⟩
    have l : Cob ξ neg := (one_a_neg h.1 h.2 t.1).2 (.inl t.2.1)
    by_cases q : QQ (Palm ξ)
    · exact ⟨l,(one_a_chi h.1 h.2 t.1 _).2 q,(one_a_chi h.1 h.2 t.1 _).2 q⟩
    · exfalso
      have p : TypeP ξ := ⟨l,fun a => q ((one_a_chi h.1 h.2 t.1 _).1 a),
        fun a => q ((one_a_chi h.1 h.2 t.1 _).1 a)⟩
      obtain ⟨ξ',x1,x2,x3⟩ := exists_ergodic_lift h.palm.cpl.1 h.palm.cpl.2
      obtain ⟨ζ,z1,z2,z3⟩ := exists_ergodic_lift h.1 h.2
      obtain ⟨ζ',y1,y2,y3⟩ := exists_ergodic_lift x1 x2
      rcases lemma_two t h.1 h.2 rfl x1 x2 x3 z1 z2 z3 y1 y2 y3 p with s | s
      · exact c 2 ζ ⟨z1,z2⟩ (.inl (by change Palm (Palm ζ) = _; rw [z3])) s
      · exact c 2 ζ' ⟨y1,y2⟩ (.inr (by change Palm (Palm ζ') = _; rw [y3,x3])) s
  · right; left
    have q : ¬ QQ (Palm ξ) := fun a => t.2.2 a.cob
    exact ⟨t,(one_a_neg h.1 h.2 t.1).2 (.inr t.2.1),fun a => q ((one_a_chi h.1 h.2 t.1 _).1 a),
      fun a => q ((one_a_chi h.1 h.2 t.1 _).1 a)⟩
  · left
    obtain ⟨q,hq,a,_⟩ := lock_letter h.1 h.2 (locked_iff.2 t.1)
    have f : ¬ Cob ξ neg := fun g => t.2.1 ((one_b h.1 hq a).1.1 g)
    refine ⟨t,?_⟩
    rcases types ξ with s | s | s | s | s
    exacts [absurd s n1,.inl s,.inr s,absurd s.1 f,absurd s.1 f]
  · right; right; right
    obtain ⟨q,hq,a,_⟩ := lock_letter h.1 h.2 (locked_iff.2 t.1)
    have f : Cob ξ neg := (one_b h.1 hq a).1.2 t.2.1
    refine ⟨t,?_⟩
    rcases types ξ with s | s | s | s | s
    exacts [absurd s n1,absurd f s.1,absurd f s.1,.inl s,.inr s]

/-- **Theorem A(a).** -/
theorem theorem_a (hn : ¬ Ergodic (zsh 1) nu) :
    ∀ᵐ ω ∂nu, ∀ i, Arrow (Palm^[i+1] (Kp ω)) (Palm^[i] (Kp ω)) := by
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [kp_iter (lemma_three hn) (i+1),kp_good] with ω c h
  rw [Function.iterate_succ_apply'] at c ⊢
  exact arrow_of_clean (h.iter i) c

#print axioms lemma_three
#print axioms theorem_a
end Kol.FL
