import RuleOne

/-! rule-modulo-eight, Theorem 1(b) and (c), and Remark 1. -/
namespace Kol.Ru
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Eb Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
open Kol.DZ.Ray (palm_cpl)
variable {ξ η θ : Law} {n : ℕ}

/-- The rule modulo 8 in one step: G(Sy) = -G(y) - y₀ + c. -/
def Rule (η : Law) : Prop := ∃ (G : (ℤ → Bool) → ZMod (2^3)) (c : ZMod (2^3)), Measurable G ∧
  ∀ᵐ y ∂η, G (zsh 1 y) = -G y-vz 3 (y 0)+c

lemma vz_not : ∀ b, vz 3 (!b) = 3-vz 3 b := by decide

lemma Rule.of_cpl (h : Rule (η.map cpl)) : Rule η := by
  obtain ⟨G,c,mG,h⟩ := h
  have m : Measurable cpl := measurable_cpl'
  refine ⟨fun y => -G (cpl y),3-c+0,(measurable_of_countable (-·)).comp (mG.comp m),?_⟩
  filter_upwards [ae_of_ae_map m.aemeasurable h] with y a
  have a : G (cpl (zsh 1 y)) = -G (cpl y)-vz 3 (!y 0)+c := a
  rw [a,vz_not]; ring

lemma clean_cpl (h : Clean η) : Clean (η.map cpl) := fun k ξ g e => by
  have m : Measurable cpl := measurable_cpl'
  refine h k ξ g (e.symm.imp_left fun e => ?_)
  rw [e,Measure.map_map m m]
  have : cpl ∘ cpl = id := funext cpl_cpl
  rw [this,Measure.map_id]

/-- A free law whose repeated lifts all have a type different from 0 obeys the rule. -/
theorem rule_free (g : Gd η) (c : Clean η) (f : ¬ Locked η) : Rule η := by
  have f : ¬ Cob η neg := fun h => f (locked_iff.2 h)
  rcases types η with t | t | t | t | t
  · exact absurd t (c 0 η g (.inl rfl))
  · refine Rule.of_cpl (rule_A2 g.cpl (clean_cpl c) ⟨?_,?_,?_⟩)
    · rw [cpl_neg]; exact f
    · rw [cpl_chi]; exact t.2.1
    · rw [cpl_chi]; exact t.2.2
  · exact rule_A2 g c t
  · exact absurd t.1 f
  · exact absurd t.1 f

theorem rule_ae (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, ¬ Locked (Kp ω) → Rule (Kp ω) := by
  filter_upwards [FL.lemma_three hn,kp_good] with ω c g f
  exact rule_free g c f

/-- The number of steps two: the alternating sum modulo 8. -/
lemma Rule.two (hη : η ∈ MX) (h : Rule η) : ∃ G : (ℤ → Bool) → ZMod (2^3), Measurable G ∧
    ∀ᵐ y ∂η, G (zsh 2 y) = G y+(vz 3 (y 0)-vz 3 (y 1)) := by
  obtain ⟨G,c,mG,h⟩ := h
  refine ⟨G,mG,?_⟩
  filter_upwards [h,(mp_zsh hη 1).quasiMeasurePreserving.ae h] with y a b
  have b : G (zsh 1 (zsh 1 y)) = -G (zsh 1 y)-vz 3 (y 1)+c := b
  rw [one_one,a] at b
  rw [b]; ring

/-- The character of ℤ/8 with value ζ at 1. -/
noncomputable def ch : AddChar (ZMod (2^3)) ℂ := ZMod.stdAddChar

lemma ch_int (m : ℤ) : ch (m : ZMod (2^3)) = om 3^m := by
  rw [om_eq]
  change ch _ = ch 1^m
  rw [← AddChar.map_zsmul_eq_zpow,zsmul_eq_mul,mul_one]

lemma ch_eight (a : ZMod (2^3)) : ch a^8 = 1 := by
  rw [← AddChar.map_nsmul_eq_pow,show 8 • a = 0 by revert a; decide,AddChar.map_zero_eq_one]

/-- **Theorem 1(b).** If ν is not ergodic, then for almost every free component η there is a
measurable G with values in the eighth roots of unity and G(S²y) = ζ^{y₀-y₁} G(y). -/
theorem theorem_one_b (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, ¬ Locked (Kp ω) →
    ∃ G : (ℤ → Bool) → ℂ, Measurable G ∧ (∀ y, G y^8 = 1) ∧
      ∀ᵐ y ∂Kp ω, G (zsh 2 y) = om 3^((val (y 0) : ℤ)-val (y 1))*G y := by
  filter_upwards [rule_ae hn,kp_good] with ω h g f
  obtain ⟨G,mG,e⟩ := (h f).two g.1
  refine ⟨fun y => ch (G y),(measurable_of_countable ch).comp mG,fun y => ch_eight _,?_⟩
  filter_upwards [e] with y a
  rw [a,AddChar.map_add_eq_mul,mul_comm,← ch_int]
  congr 2
  unfold vz; push_cast; rfl

/-- An additive equation can be solved on the run starts. -/
lemma ext_base (hξ : ξ ∈ MX) {G ψ : (ℤ → Bool) → ZMod (2^n)} (mG : Measurable G) (mψ : Measurable ψ)
    (h0 : ∀ᵐ x ∂mB ξ, G (fr x) = G x+(ψ x+if x 0 = x 1 then ψ (zsh 1 x) else 0)) :
    ∃ W : (ℤ → Bool) → ZMod (2^n), Measurable W ∧ ∀ᵐ x ∂ξ, W (zsh 1 x) = W x+ψ x := by
  have h := (base_ae hξ).1 h0
  refine ⟨fun x => if x (-1) = x 0 then G (zsh (-1) x)+ψ (zsh (-1) x) else G x,
    Measurable.ite (measurableSet_two (· = ·) (-1) 0)
      (meas2 (·+·) (mG.comp (measurable_zsh _)) (mψ.comp (measurable_zsh _))) mG,?_⟩
  filter_upwards [h,(mp_zsh hξ (-1)).quasiMeasurePreserving.ae h,ae_Xs hξ] with x a b hx
  have hN := noTri_of_mem_Xs hx
  have n1 := hN (-1)
  have n2 := hN (-2)
  norm_num at n1 n2
  have e0 : zsh 1 x (-1) = x 0 := rfl
  have e1 : zsh 1 x 0 = x 1 := rfl
  rw [e0,e1,back_one]
  by_cases h1 : x 0 = x 1
  · have h2 : ¬ x (-1) = x 0 := fun h => n1 h h1
    rw [ite_eq_left h1,ite_eq_right h2]
  · rw [ite_eq_right h1]
    by_cases h2 : x (-1) = x 0
    · rw [ite_eq_left h2]
      have o : zsh (-1) x 0 = zsh (-1) x 1 := h2
      have c := b (mem_Bs_iff.2 fun h => n2 h h2)
      rw [fr_eq,ite_eq_left o,two_back',ite_eq_left o,one_back] at c
      rw [c,add_assoc]
    · rw [ite_eq_right h2]
      have c := a (mem_Bs_iff.2 h2)
      rwa [fr_eq,ite_eq_right h1,ite_eq_right h1,add_zero] at c

/-- The step 2x₀-3 of Theorem 1(c), that is -1 for the letter 1 and 1 for the letter 2. -/
lemma sg_eq : ∀ b, sg b = 2*vz 3 b-3 := by decide

lemma up_check : ∀ (a k : ZMod (2^3)) (c p : Bool),
    (if (!c) = true then -a-vz 3 p+k else -(-a-vz 3 p+k)+k) =
      (if c = true then a else -a+k)+(sg c+if p = true then sg c else 0) := by decide

/-- **Theorem 1(c)**, for one law: on a lift of a law with the rule the letters 2 count against the
letters 1 modulo 8. -/
theorem Rule.lift (g : Gd ξ) (h : Rule (Palm ξ)) : ∃ W : (ℤ → Bool) → ZMod (2^3), Measurable W ∧
    ∀ᵐ x ∂ξ, W (zsh 1 x) = W x+sg (x 0) := by
  obtain ⟨G,k,mG,h⟩ := h
  have mS : Measurable fun x : ℤ → Bool => sg (x 0) := (measurable_of_countable sg).comp (meas_at 0)
  refine ext_base (G := fun x => if x 0 = true then G (Dz x) else -G (Dz x)+k) g.1
    (Measurable.ite (measurableSet_letter true) (mG.comp measurable_Dz)
      ((measurable_of_countable fun a => -a+k).comp (mG.comp measurable_Dz))) mS ?_
  have h' := (palm_ae (measurableSet_eq_fun (mG.comp (measurable_zsh 1))
    (meas2 (fun a b => -a-vz 3 b+k) mG (meas_at 0)))).1 h
  filter_upwards [h',ae_Q g.1] with x a hx
  obtain ⟨s1,s2⟩ := fr_spec hx
  have a : G (zsh 1 (Dz x)) = -G (Dz x)-vz 3 (Dz x 0)+k := a
  rw [s2,s1.2.2,a,up_check,Dz_zero]
  congr 2
  by_cases e : x 0 = x 1
  · have : zsh 1 x 0 = x 0 := by rw [e]; rfl
    rw [ite_eq_left e,ite_eq_left (decide_eq_true e),this]
  · rw [ite_eq_right e,ite_eq_right (by simpa using e)]

/-- **Theorem 1(c)** for the lifts of almost every free component. -/
theorem theorem_one_c (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, ¬ Locked (Kp ω) →
    ∀ ξ, Gd ξ → Palm ξ = Kp ω → ∃ W : (ℤ → Bool) → ℂ, Measurable W ∧ (∀ x, W x^8 = 1) ∧
      ∀ᵐ x ∂ξ, W (zsh 1 x) = om 3^(2*(val (x 0) : ℤ)-3)*W x := by
  filter_upwards [rule_ae hn] with ω h f ξ g e
  obtain ⟨W,mW,a⟩ := Rule.lift g (e.symm ▸ h f)
  refine ⟨fun y => ch (W y),(measurable_of_countable ch).comp mW,fun y => ch_eight _,?_⟩
  filter_upwards [a] with y a
  rw [a,AddChar.map_add_eq_mul,mul_comm,← ch_int,sg_eq]
  congr 2
  unfold vz; push_cast; rfl

/-- **Theorem 1(c)** for almost every balanced component. -/
theorem theorem_one_c_bal (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, (Kp ω).map cpl = Kp ω →
    ∃ W : (ℤ → Bool) → ℂ, Measurable W ∧ (∀ x, W x^8 = 1) ∧
      ∀ᵐ x ∂Kp ω, W (zsh 1 x) = om 3^(2*(val (x 0) : ℤ)-3)*W x := by
  filter_upwards [kp_iter (p := fun η => ¬ Locked η → ∀ ξ, Gd ξ → Palm ξ = η → ∃ W : (ℤ → Bool) → ℂ,
      Measurable W ∧ (∀ x, W x^8 = 1) ∧ ∀ᵐ x ∂ξ, W (zsh 1 x) = om 3^(2*(val (x 0) : ℤ)-3)*W x)
    (theorem_one_c hn) 1,kp_good] with ω h g b
  exact h (fun l => (lemma1_3 g.1 g.2).1 b l) _ g rfl

/-- (b) from (c), read backwards. -/
theorem rule_of_lift (g : Gd ξ) (f : ¬ Cob (Palm ξ) neg) {W : (ℤ → Bool) → ZMod (2^3)}
    (mW : Measurable W) (h : ∀ᵐ x ∂ξ, W (zsh 1 x) = W x+sg (x 0)) :
    ∃ G : (ℤ → Bool) → ZMod (2^3), Measurable G ∧
      ∀ᵐ y ∂Palm ξ, G (zsh 2 y) = G y+(vz 3 (y 0)-vz 3 (y 1)) := by
  have hX := ae_Xs (MX.palm_mem g.1)
  have mS : Measurable fun x : ℤ → Bool => sg (x 0) := (measurable_of_countable sg).comp (meas_at 0)
  have r := (half g.1 g.2 (fun l => f (locked_iff.1 l)) (measurableSet_eq_fun (mW.comp measurable_fr)
    (meas2 (·+·) mW (meas2 (·+·) mS (Measurable.ite (measurableSet_two (· = ·) 0 1)
      (mS.comp (measurable_zsh 1)) measurable_const))))).1 (run_add g.1 h)
  have r : ∀ᵐ y ∂Palm ξ, ∀ c, W (lf (!c) (zsh 1 y)) = W (lf c y)+sg c*vz 3 (y 0) := by
    filter_upwards [r,hX] with y b hy c
    have b : W (fr (lf c y)) = W (lf c y)+(sg (lf c y 0)+if lf c y 0 = lf c y 1 then
      sg (zsh 1 (lf c y) 0) else 0) := b c
    rw [fr_lf hy,lf_zero hy] at b
    rw [b]
    congr 1
    by_cases e : y 0 = true
    · rw [ite_eq_left ((lf_same hy c).2 e |>.symm ▸ (lf_zero hy c).symm),lf_next hy c e,e]
      clear b; revert c; decide
    · rw [ite_eq_right fun x => e ((lf_same hy c).1 (by rw [lf_zero hy]; exact x)),
        Bool.eq_false_of_not_eq_true e]
      clear b; revert c; decide
  refine ⟨_,mW.comp (measurable_lf true),?_⟩
  filter_upwards [r,(mp_zsh g.palm.1 1).quasiMeasurePreserving.ae r] with y a b
  have b : W (lf true (zsh 1 (zsh 1 y))) = W (lf false (zsh 1 y))+sg false*vz 3 (y 1) := b false
  rw [one_one,show W (lf false (zsh 1 y)) = _ from a true] at b
  change W (lf true (zsh 2 y)) = W (lf true y)+_
  rw [b]
  simp only [sg,ite_true]; simp only [Bool.false_eq_true,ite_false]; ring

#print axioms theorem_one_b
#print axioms theorem_one_c
#print axioms theorem_one_c_bal
#print axioms rule_of_lift
end Kol.Ru
