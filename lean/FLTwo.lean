import FLTypes

/-! free-levels, Lemma 2: a law of type A1 with a lift of type P has a two-step lift of type 0,
or its exchange does. -/
namespace Kol.FL
open Kol.TT Kol.TZ Kol.FG Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {μ ξ η ζ : Measure (ℤ → Bool)}

lemma lock_run (hξ : ξ ∈ MX) {q : (ℤ → Bool) → Bool} (h : ∀ᵐ z ∂ξ, q (zsh 1 z) = !q z) :
    ∀ᵐ z ∂mB ξ, q (fr z) = (chi false (Dz z) ^^ q z) := by
  refine (base_ae hξ).2 ?_
  filter_upwards [h,(mp_zsh hξ 1).quasiMeasurePreserving.ae h] with z a b _
  rw [one_one,a] at b
  unfold chi
  rw [fr_eq,Dz_zero]
  by_cases e : z 0 = z 1
  · rw [ite_eq_left e,b,decide_eq_true e]; cases q z <;> rfl
  · rw [ite_eq_right e,a,decide_eq_false e]; cases q z <;> rfl

/-- Step 1 of Lemma 2, for any solution G of the equation of -1. -/
theorem lift_step (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (hf : ¬ Cob (Palm ξ) neg)
    {G : Bool → (ℤ → Bool) → Bool} (hG : ∀ c, Measurable (G c))
    (g : ∀ᵐ y ∂Palm ξ, ∀ c, G (!c) (zsh 1 y) = (chi false y ^^ G c y))
    {q : (ℤ → Bool) → Bool} (hq : Measurable q) (hl : ∀ᵐ z ∂ξ, q (zsh 1 z) = !q z)
    {i : Bool} (hc : Cob ξ (psi q i)) :
    ∃ (s : Bool) (h : (ℤ → Bool) → Bool), Measurable h ∧
      ∀ᵐ y ∂Palm ξ, h (zsh 2 y) = ((y 0 || (G false y ^^ s)) ^^ h y) := by
  have hP := MX.palm_mem hξ
  have hX := ae_Xs hP
  have hf' : ¬ Locked (Palm ξ) := fun a => hf (locked_iff.1 a)
  have run := lock_run hξ hl
  have hQ := ae_Q hξ
  have mD : Measurable fun x : ℤ → Bool => (q x ^^ G (x 0) (Dz x)) :=
    meas_xor hq (measurable_pick hG)
  have g0 : ∀ᵐ x ∂mB ξ, ∀ c, G (!c) (zsh 1 (Dz x)) = (chi false (Dz x) ^^ G c (Dz x)) := by
    refine (palm_ae ?_).1 g
    have e : {y | ∀ c, G (!c) (zsh 1 y) = (chi false y ^^ G c y)} =
        ⋂ c, {y | G (!c) (zsh 1 y) = (chi false y ^^ G c y)} := by ext y; simp
    rw [e]
    exact MeasurableSet.iInter fun c => measurableSet_eq_fun ((hG _).comp (measurable_zsh 1))
      (meas_xor (measurable_chi _) (hG _))
  obtain ⟨s,hs⟩ := inv_const (base_ergodic hξ he) mD (by
    filter_upwards [run,hQ,g0] with x a b c
    obtain ⟨s1,s2⟩ := fr_spec b
    rw [a,s2,s1.2.2,c (x 0)]
    generalize chi false (Dz x) = p; generalize q x = r; generalize G (x 0) (Dz x) = t
    revert p r t; decide)
  have hs' := (half hξ he hf' (measurableSet_eq_fun mD measurable_const)).1 hs
  have mq : Measurable fun z => q (zsh 1 z) := hq.comp (measurable_zsh 1)
  have hl' := (half hξ he hf' (measurableSet_eq_fun mq (meas_not hq))).1
    ((base_ae hξ).2 (hl.mono fun _ a _ => a))
  obtain ⟨H,hH,k⟩ := (cob_free hξ he hf' (measurable_psi hq i)).1 hc
  refine ⟨s ^^ !i,H false,hH _,?_⟩
  filter_upwards [k,(mp_zsh hP 1).quasiMeasurePreserving.ae k,hs',hl',hX] with y a b c l hy
  have hy' : zsh 1 y ∈ Xs := zsh_mem_Xs hy 1
  have two : ∀ z ∈ Xs, col (psi q i) (lf true z) = false := fun z hz => by
    have o := lf_one hz true
    unfold col psi
    rw [Dz_lf hz]
    unfold chi at *
    rw [o,lf_zero hz]
    generalize q (zsh 1 (lf true z)) = r; generalize q (lf true z) = t; generalize z 0 = p
    cases i <;> cases p <;> cases r <;> cases t <;> rfl
  have one : col (psi q i) (lf false y) = (y 0 || (G false y ^^ (s ^^ !i))) := by
    have o := lf_one hy false
    have c0 := c false
    have l0 := l false
    rw [lf_zero hy,Dz_lf hy] at c0
    unfold col psi
    rw [Dz_lf hy]
    unfold chi at *
    rw [o,lf_zero hy,l0]
    revert c0
    generalize q (lf false y) = r; generalize G false y = t; generalize y 0 = p
    cases i <;> cases p <;> cases r <;> cases t <;> cases s <;> decide
  have a1 := a false
  have b1 := b true
  rw [one] at a1
  rw [two _ hy',one_one,Bool.false_xor] at b1
  change H false _ = H true _ at b1
  change H true _ = _ at a1
  rw [b1,a1]

/-- A law without type 0 whose derivative has type P gives a character on the derivative. -/
lemma lift_char (hζ : ζ ∈ MX) (he : Ergodic (zsh 1) ζ) (hP : TypeP (Palm ζ)) (h0 : ¬ Type0 ζ) :
    ∃ q : (ℤ → Bool) → Bool, Measurable q ∧ (∀ᵐ z ∂Palm ζ, q (zsh 1 z) = !q z) ∧
      ∃ i, Cob (Palm ζ) (psi q i) := by
  obtain ⟨q,hq,a,b⟩ := lock_letter hζ he (locked_iff.2 hP.1)
  obtain ⟨n,c⟩ := one_b hζ hq a
  refine ⟨q,hq,b,?_⟩
  by_contra! g
  exact h0 ⟨fun k => hP.2.1 (n.1 k),fun k => g _ ((c _).1 k),fun k => g _ ((c _).1 k)⟩

/-- **Lemma 2.** ξ is a lift of η and ξ' a lift of its exchange; ζ and ζ' are lifts of those. -/
theorem lemma_two {ξ' ζ' : Measure (ℤ → Bool)} (hη : TypeA false η)
    (hξ : ξ ∈ MX) (he : Ergodic (zsh 1) ξ) (p : Palm ξ = η)
    (hξ' : ξ' ∈ MX) (he' : Ergodic (zsh 1) ξ') (p' : Palm ξ' = η.map cpl)
    (hζ : ζ ∈ MX) (hz : Ergodic (zsh 1) ζ) (r : Palm ζ = ξ)
    (hζ' : ζ' ∈ MX) (hz' : Ergodic (zsh 1) ζ') (r' : Palm ζ' = ξ')
    (hP : TypeP ξ) : Type0 ζ ∨ Type0 ζ' := by
  by_contra! no
  obtain ⟨f0,⟨g,hg,g1⟩,f2⟩ := hη
  have hηM : η ∈ MX := p ▸ MX.palm_mem hξ
  have m : Measurable cpl := measurable_cpl'
  have fp : ¬ Cob (Palm ξ) neg := by rwa [p]
  have fp' : ¬ Cob (Palm ξ') neg := by rw [p',cpl_neg]; exact f0
  have noQ : ¬ QQ η := fun h => hP.2.1 ((one_a_chi hξ he fp false).2 (by rwa [p]))
  have noQ' : ¬ QQ (η.map cpl) := fun h => f2
    ((cpl_chi (η := η) false).1 h.cob)
  have hP' : TypeP ξ' := by
    refine ⟨(one_a_neg hξ' he' fp').2 (.inr ?_),fun h => noQ' ?_,fun h => noQ' ?_⟩
    · rw [p',cpl_chi]; exact ⟨g,hg,g1⟩
    · rw [← p']; exact (one_a_chi hξ' he' fp' _).1 h
    · rw [← p']; exact (one_a_chi hξ' he' fp' _).1 h
  obtain ⟨q,hq,l,i,c⟩ := lift_char hζ hz (r.symm ▸ hP) no.1
  obtain ⟨q',hq',l',i',c'⟩ := lift_char hζ' hz' (r'.symm ▸ hP') no.2
  rw [r] at l c
  rw [r'] at l' c'
  obtain ⟨s,h,hh,h1⟩ := lift_step (G := fun _ => g) hξ he fp (fun _ => hg)
    (by rw [p]; exact g1.mono fun y a _ => a) hq l c
  rw [p] at h1
  have g2 : ∀ᵐ y ∂Palm ξ', ∀ d : Bool, (!d ^^ g (cpl (zsh 1 y))) =
      (chi false y ^^ (d ^^ g (cpl y))) := by
    rw [p']
    have e : ∀ᵐ y ∂η.map cpl, g (cpl (zsh 1 y)) = (chi false (cpl y) ^^ g (cpl y)) := by
      refine (ae_map_iff m.aemeasurable (measurableSet_eq_fun ((hg.comp m).comp (measurable_zsh 1))
        (meas_xor ((measurable_chi _).comp m) (hg.comp m)))).2 ?_
      filter_upwards [g1] with y a
      dsimp only [Function.comp_apply]
      rw [show cpl (zsh 1 (cpl y)) = zsh 1 y by
        change cpl (cpl (zsh 1 y)) = _; rw [cpl_cpl],cpl_cpl]
      exact a
    filter_upwards [e] with y a d
    rw [a,chi_cpl]
    unfold chi
    generalize y 0 = u; generalize g (cpl y) = v
    cases d <;> cases u <;> cases v <;> rfl
  obtain ⟨t,k,hk,k1⟩ := lift_step (G := fun d y => (d ^^ g (cpl y))) hξ' he' fp'
    (fun d => meas_xor measurable_const (hg.comp m)) g2 hq' l' c'
  rw [p'] at k1
  have k2 := ae_of_ae_map m.aemeasurable k1
  -- u = h k
  have key : ∀ᵐ y ∂η, (h (zsh 2 y) ^^ k (cpl (zsh 2 y))) =
      ((if y 0 then (g y ^^ !t) else (g y ^^ !s)) ^^ (h y ^^ k (cpl y))) := by
    filter_upwards [h1,k2] with y a b
    change k (cpl (zsh 2 y)) = _ at b
    rw [a,b,cpl_cpl]
    change ((y 0 || (g y ^^ s)) ^^ h y ^^ ((!y 0 || (false ^^ g y ^^ t)) ^^ k (cpl y))) = _
    generalize y 0 = a0; generalize g y = a1; generalize h y = a2; generalize k (cpl y) = a3
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases s <;> cases t <;> rfl
  -- g is a constant times a two-step coboundary
  have main : ∃ (e : Bool) (v : (ℤ → Bool) → Bool), Measurable v ∧
      ∀ᵐ y ∂η, g y = (e ^^ (v (zsh 2 y) ^^ v y)) := by
    have mu : Measurable fun y => (h y ^^ k (cpl y)) := meas_xor hh (hk.comp m)
    by_cases st : s = t
    · refine ⟨!s,_,mu,?_⟩
      filter_upwards [key] with y a
      rw [a,← st]
      generalize g y = a1; generalize h y = a2; generalize k (cpl y) = a3
      cases y 0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases s <;> rfl
    · have st' : t = !s := by cases s <;> cases t <;> first | rfl | exact absurd rfl st
      refine ⟨s,fun y => (h (zsh (-1) y) ^^ k (cpl (zsh (-1) y))),
        mu.comp (measurable_zsh (-1)),?_⟩
      have a := (mp_zsh hηM (-1)).quasiMeasurePreserving.ae key
      have b := (mp_zsh hηM (-1)).quasiMeasurePreserving.ae g1
      filter_upwards [a,b] with y a b
      rw [one_back] at b
      have e : zsh (-1) (zsh 2 y) = zsh 2 (zsh (-1) y) := by
        funext z; simp only [zsh_apply]; congr 1; omega
      rw [e,a,b,st']
      unfold chi
      generalize zsh (-1) y = w
      generalize w 0 = a0; generalize g w = a1; generalize h w = a2; generalize k (cpl w) = a3
      cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases s <;> rfl
  obtain ⟨e,v,hv,a⟩ := main
  refine noQ ⟨fun y => (v (zsh 1 y) ^^ v y),meas_xor (hv.comp (measurable_zsh 1)) hv,?_⟩
  filter_upwards [a,(mp_zsh hηM 1).quasiMeasurePreserving.ae a,g1] with y a b c
  have o : zsh 2 (zsh 1 y) = zsh 1 (zsh 2 y) := by
    funext z; simp only [zsh_apply]; congr 1; omega
  rw [b,a,o] at c
  revert c
  generalize v (zsh 1 (zsh 2 y)) = a0; generalize v (zsh 1 y) = a1
  generalize v (zsh 2 y) = a2; generalize v y = a3; generalize chi false y = a4
  cases e <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

#print axioms lemma_two
end Kol.FL
