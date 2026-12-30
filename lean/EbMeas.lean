import EbExit

/-! equal-types-phases, Section 6: the eigenvalue i, w = 0 and "nonexit" are measurable properties
of a law. They are read off from the fair lifts of the law, with the help of Theorem 1(a). -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology ProbabilityTheory
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η θ : Law}

/-- A property of the components of the derived law holds for the derivatives of the components. -/
lemma comp_palm (h : ξ ∈ MX) [IsFiniteMeasure ξ] [IsFiniteMeasure (Palm ξ)] {p : Law → Prop}
    (a : ∀ᵐ ω ∂Palm ξ, p (cK (Palm ξ) ω)) : ∀ᵐ ω ∂ξ, p (Palm (cK ξ ω)) :=
  palm_components h a

/-- Every component of the fair lift is a lift. -/
lemma comp_ext (g : Gd θ) [IsFiniteMeasure (FG.ext θ)] : ∀ᵐ ω ∂FG.ext θ, Palm (cK (FG.ext θ) ω) = θ := by
  have := MX.prob g.1
  have e := Palm_ext g.1
  have key : ∀ (m : Law) (_ : IsFiniteMeasure m), m = θ → ∀ᵐ ω ∂m, cK m ω = θ := by
    rintro m _ rfl; exact cmp_of_ergodic g.1 g.2
  have : IsFiniteMeasure (Palm (FG.ext θ)) := by rw [e]; infer_instance
  exact comp_palm (p := fun η => η = θ) (ext_mem g.1) (key _ _ e)

lemma comp_ext_two (g : Gd θ) [IsFiniteMeasure (FG.ext (FG.ext θ))] :
    ∀ᵐ ω ∂FG.ext (FG.ext θ), Palm (Palm (cK (FG.ext (FG.ext θ)) ω)) = θ := by
  have m := ext_mem g.1
  have := MX.prob m
  have e := Palm_ext m
  have key : ∀ (m : Law) (_ : IsFiniteMeasure m), m = FG.ext θ → ∀ᵐ ω ∂m, Palm (cK m ω) = θ := by
    rintro m _ rfl; exact comp_ext g
  have : IsFiniteMeasure (Palm (FG.ext (FG.ext θ))) := by rw [e]; infer_instance
  exact comp_palm (p := fun η => Palm η = θ) (ext_mem m) (key _ _ e)

lemma measurable_ext : Measurable (FG.ext : Law → Law) := by
  have m0 : ∀ {S : Set (ℤ → Bool)}, MeasurableSet S → Measurable fun θ : Law => ext0 θ S := fun {S} hS => by
    simp only [ext0_apply hS]
    have l : MeasurableSet (Lt true) := measurableSet_letter true
    exact ((Measure.measurable_coe (measurable_lf _ hS)).add (Measure.measurable_coe (measurable_lf _ hS))).add
      ((Measure.measurable_coe ((measurable_lg _ hS).inter l)).add
        (Measure.measurable_coe ((measurable_lg _ hS).inter l)))
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  simp only [FG.ext,smul_apply,smul_eq_mul]
  exact (m0 .univ).inv.mul (m0 hS)

/-! ### β₂ as a measurable function of the law -/

noncomputable def dI (n H : ℕ) (η : Law) : ℝ := 1-(∫⁻ x, ENNReal.ofReal (Dn 2 n H x) ∂η).toReal
lemma measurable_dI (n H : ℕ) : Measurable (dI n H) :=
  measurable_const.sub (Measure.measurable_lintegral (measurable_Dn 2 n H).ennreal_ofReal).ennreal_toReal
noncomputable def ub (η : Law) : ℝ := limsup (fun n => limsup (fun H => dI n H η) atTop) atTop
lemma measurable_ub : Measurable ub := .limsup fun n => .limsup fun H => measurable_dI n H

lemma ub_eq (h : η ∈ MX) [IsFiniteMeasure η] : ub η = beta 2 η := by
  have a : ∀ n, limsup (fun H => dI n H η) atTop = ps 2 n η := fun n => by
    refine ((ps_lim h 2 n).congr' ?_).limsup_eq
    filter_upwards [eventually_ge_atTop n] with H k
    rw [phi_eq h 2 k,dI,integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => Dn_nonneg 2 n H x)
      (measurable_Dn 2 n H).aestronglyMeasurable]
  unfold ub
  simp only [a]
  exact (theorem_one_a h (by omega)).limsup_eq

/-! ### Measurable properties -/

/-- On the good laws the property Q is given by a measurable set. -/
def Mg (Q : Law → Prop) : Prop := ∃ S : Set Law, MeasurableSet S ∧ ∀ θ, Gd θ → (Q θ ↔ θ ∈ S)
lemma Mg.not {Q : Law → Prop} (a : Mg Q) : Mg fun θ => ¬ Q θ := by
  obtain ⟨S,m,h⟩ := a; exact ⟨Sᶜ,m.compl,fun θ g => not_congr (h θ g)⟩
lemma Mg.and {Q R : Law → Prop} (a : Mg Q) (b : Mg R) : Mg fun θ => Q θ ∧ R θ := by
  obtain ⟨S,m,h⟩ := a; obtain ⟨T,n,k⟩ := b
  exact ⟨S ∩ T,m.inter n,fun θ g => and_congr (h θ g) (k θ g)⟩
lemma Mg.and' {Q R : Law → Prop} (a : Mg Q)
    (b : ∃ S : Set Law, MeasurableSet S ∧ ∀ θ, Gd θ → Q θ → (R θ ↔ θ ∈ S)) : Mg fun θ => Q θ ∧ R θ := by
  obtain ⟨S,m,h⟩ := a; obtain ⟨T,n,k⟩ := b
  refine ⟨S ∩ T,m.inter n,fun θ g => ⟨fun x => ⟨(h θ g).1 x.1,(k θ g x.1).1 x.2⟩,fun x => ?_⟩⟩
  have q := (h θ g).2 x.1
  exact ⟨q,(k θ g q).2 x.2⟩
lemma mg_cob {φ : (ℤ → Bool) → Bool} (h : Measurable φ) : Mg fun θ => Cob θ φ :=
  ⟨Cs φ,meas_Cs h,fun _ g => (mem_Cs h g).symm⟩
lemma mg_A (i : Bool) : Mg (TypeA i) :=
  (mg_cob measurable_neg).not.and ((mg_cob (measurable_chi _)).and (mg_cob (measurable_chi _)).not)
lemma mg_P : Mg TypeP :=
  (mg_cob measurable_neg).and ((mg_cob (measurable_chi _)).not.and (mg_cob (measurable_chi _)).not)
lemma mg_T : Mg TypeT :=
  (mg_cob measurable_neg).and ((mg_cob (measurable_chi _)).and (mg_cob (measurable_chi _)))

lemma half_or {P : Prop} {b : ℝ} (e0 : P → b = 0) (e1 : ¬ P → b = 1/2) : P ↔ b = 0 :=
  ⟨e0,fun h => by_contra fun n => by rw [e1 n] at h; norm_num at h⟩

lemma beta_const [IsProbabilityMeasure η] {P : Prop}
    (a : ∀ᵐ ω ∂η, (P ↔ Ev (Palm (cK η ω)) (om 2))) : P ↔ beta 2 η = 0 := by
  rw [beta_two]
  refine half_or (fun p => ?_) (fun p => ?_)
  · rw [BE,(measureReal_eq_zero_iff (measure_ne_top _ _)).2
      (measure_eq_zero_iff_ae_notMem.2 (a.mono fun ω e => not_not.2 (e.1 p))),zero_div]
  · have : η {ω | ¬ Ev (Palm (cK η ω)) (om 2)} = 1 := by
      rw [measure_congr (t := univ) (eventuallyEqSet_univ.2 (a.mono fun ω e t => p (e.2 t))),measure_univ]
    rw [BE,measureReal_def,this]; norm_num

lemma mg_I : Mg fun θ => Ck θ 2 := by
  refine ⟨{θ | ub (FG.ext θ) = 0},(measurable_ub.comp measurable_ext) (measurableSet_singleton 0),fun θ g => ?_⟩
  have m := ext_mem g.1
  have := MX.prob m
  have := MX.prob g.1
  change _ ↔ ub (FG.ext θ) = 0
  rw [ub_eq m]
  refine beta_const ((comp_ext g).mono fun ω e => ?_)
  rw [e]; exact (ev_iff g.2 2).symm

lemma mg_W : Mg fun θ => Locked θ ∧ Wq θ := by
  refine (show Mg Locked from ?_).and' ?_
  · obtain ⟨S,m,h⟩ := mg_cob measurable_neg
    exact ⟨S,m,fun θ g => locked_iff.trans (h θ g)⟩
  refine ⟨{θ | ub (FG.ext (FG.ext θ)) = 0},
    (measurable_ub.comp (measurable_ext.comp measurable_ext)) (measurableSet_singleton 0),fun θ g L => ?_⟩
  have m := ext_mem (ext_mem g.1)
  have := MX.prob m
  change _ ↔ ub (FG.ext (FG.ext θ)) = 0
  rw [ub_eq m]
  refine beta_const ?_
  filter_upwards [comp_ext_two g,Sr.good_cK m] with ω e k
  have := MX.prob k.palm.1
  rw [ev_iff k.palm.2 2]
  have c := class_i k.palm (by rw [e]; exact L)
  rw [e] at c; exact c.symm

/-- θ is the derivative of a law of type T. -/
def Nx (θ : Law) : Prop := ∃ ξ, Gd ξ ∧ Palm ξ = θ ∧ TypeT ξ

/-- The lifts of a law of type T have type P or T, and all have the same type. -/
lemma lift_T (k : Gd ξ) (t : TypeT (Palm ξ)) : (TypeP ξ ∧ ¬ Nx (Palm ξ)) ∨ (TypeT ξ ∧ Nx (Palm ξ)) := by
  obtain ⟨q,mq,q1,q2⟩ := lock_letter k.1 k.2 (locked_iff.2 t.1)
  obtain ⟨n,c⟩ := one_b k.1 mq q1
  have hn := n.2 t.2.1
  have s : ∀ i, Cob ξ (chi i) → Cob ξ (chi !i) := fun i h => (hn.add h).congr (neg_add i)
  have up : ∀ i, Cob ξ (chi i) → TypeT ξ := fun i h => ⟨hn,by cases i; exacts [⟨h,s _ h⟩,⟨s _ h,h⟩]⟩
  by_cases x : TypeT ξ
  · exact .inr ⟨x,ξ,k,rfl,x⟩
  · refine .inl ⟨⟨hn,fun h => x (up _ h),fun h => x (up _ h)⟩,?_⟩
    rintro ⟨ζ,g,r,z⟩
    obtain ⟨p,mp,a,hp⟩ := t_data g (by rw [r]; exact t) z
    rw [r] at a hp
    obtain ⟨b,hb⟩ := two_alt k.palm.2 mp mq a q2
    refine x (up false ((c false).2 ((hp (b ^^ false)).ae (hb.mono fun y e => ?_))))
    unfold psi
    rw [e]; cases b <;> cases p y <;> rfl

lemma mg_N : Mg fun θ => TypeT θ ∧ Nx θ := by
  refine mg_T.and' ⟨{θ | FG.ext θ (Dc (chi false)) ≠ 0},
    (((Measure.measurable_coe (measurableSet_Dc (measurable_chi _))).comp measurable_ext)
      (measurableSet_singleton 0)).compl,fun θ g t => ?_⟩
  have m := ext_mem g.1
  have := MX.prob m
  have mD := measurableSet_Dc (measurable_chi false)
  have z : ∀ {E}, MeasurableSet E → (∀ᵐ ω ∂FG.ext θ, cK (FG.ext θ) ω E = 0) → FG.ext θ E = 0 := fun {E} hE a => by
    have b := congrArg (fun m : Law => m E) (bind_cK (μ := FG.ext θ))
    simp only [Measure.bind_apply hE (cK (FG.ext θ)).measurable.aemeasurable] at b
    rw [← b,lintegral_congr_ae a,lintegral_zero]
  change _ ↔ FG.ext θ (Dc (chi false)) ≠ 0
  constructor
  · intro h e
    have c : FG.ext θ (Dc (chi false))ᶜ = 0 := z mD.compl (by
      filter_upwards [comp_ext g,Sr.good_cK m] with ω r k
      have := MX.prob k.1
      refine dc_one k.2 ?_
      rcases lift_T k (by rw [r]; exact t) with a | a
      · exact absurd h (by rw [r] at a; exact a.2)
      · exact a.1.2.1)
    have := measure_add_measure_compl (μ := FG.ext θ) mD
    rw [e,c,add_zero,measure_univ] at this
    exact zero_ne_one this
  · intro h
    by_contra n
    refine h (z mD ?_)
    filter_upwards [comp_ext g,Sr.good_cK m] with ω r k
    have := MX.prob k.1
    refine dc_zero (measurable_chi _) k.2 ?_
    rcases lift_T k (by rw [r]; exact t) with a | a
    · exact a.1.2.1
    · exact absurd a.2 (by rw [r]; exact n)

#print axioms mg_I
#print axioms mg_W
#print axioms mg_N
end Kol.Eb
