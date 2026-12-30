import EbBound

/-! equal-types-phases, Lemma 8: if Dekking's law is not ergodic, the lift of a component of type A1
has the eigenvalue i. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η : Law}

/-- A function on the run starts that grows by the length of each run gives a clock. -/
lemma clock_base (hξ : ξ ∈ MX) {k : ℕ} {G : (ℤ → Bool) → ZMod (2^k)} (hG : Measurable G)
    (h0 : ∀ᵐ x ∂mB ξ, G (fr x) = G x+val (Dz x 0)) : Ck ξ k := by
  have h := (base_ae hξ).1 h0
  refine ⟨fun x => if x (-1) = x 0 then G (zsh (-1) x)+1 else G x,
    Measurable.ite (measurableSet_two (· = ·) (-1) 0)
      ((measurable_of_countable (·+1)).comp (hG.comp (measurable_zsh _))) hG,?_⟩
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
      rw [fr_eq,ite_eq_left o,two_back',Dz_zero,decide_eq_true o] at c
      rw [c,add_assoc]
      congr 1
      simp only [val,ite_true]; norm_num
    · rw [ite_eq_right h2]
      have c := a (mem_Bs_iff.2 h2)
      rw [fr_eq,ite_eq_right h1,Dz_zero,decide_eq_false h1] at c
      rw [c]; simp [val]

/-- The values modulo 4 of the eigenfunction. -/
def kp (b : Bool) : ZMod (2^2) := if b then 1 else 0

def kq (d u g c : Bool) : ZMod (2^2) := 2*kp u+kp g+2*kp d*kp c

lemma measurable_kq (d : Bool) : Measurable fun p : (Bool × Bool) × Bool => kq d p.1.1 p.1.2 p.2 :=
  measurable_of_countable _

lemma kp_step (p g u u' d c : Bool) (h : u' = (((p || g) ^^ d) ^^ u)) :
    kq d u' ((p == false) ^^ g) (!c) = kq d u g c+(val p : ZMod (2^2)) := by
  subst h
  revert p g u d c; decide

attribute [irreducible] kq

lemma measurable_kqc (d : Bool) {α : Type*} [MeasurableSpace α] {u g c : α → Bool} (hu : Measurable u)
    (hg : Measurable g) (hc : Measurable c) : Measurable fun x => kq d (u x) (g x) (c x) := by
  have m : Measurable fun x => ((u x,g x),c x) := (hu.prodMk hg).prodMk hc
  exact Measurable.comp (g := fun p : (Bool × Bool) × Bool => kq d p.1.1 p.1.2 p.2) (measurable_kq d) m

/-- Step 4: the eigenfunction. -/
lemma four_clock (hξ : ξ ∈ MX) {g u : (ℤ → Bool) → Bool} (hg : Measurable g) (hu : Measurable u) (d : Bool)
    (a : ∀ᵐ y ∂Palm ξ, g (zsh 1 y) = (chi false y ^^ g y))
    (b : ∀ᵐ y ∂Palm ξ, u (zsh 1 y) = (((y 0 || g y) ^^ d) ^^ u y)) : Ck ξ 2 := by
  have m0 : Measurable fun x : ℤ → Bool => x 0 := meas_at 0
  refine clock_base (k := 2) hξ (G := fun x => kq d (u (Dz x)) (g (Dz x)) (x 0)) ?_ ?_
  · exact measurable_kqc d (hu.comp measurable_Dz) (hg.comp measurable_Dz) m0
  · have a' := (palm_ae (measurableSet_eq_fun (hg.comp (measurable_zsh 1)) (meas_xor (measurable_chi _) hg))).1 a
    have b' := (palm_ae (measurableSet_eq_fun (hu.comp (measurable_zsh 1)) (meas_xor (meas_xor
      ((measurable_of_countable fun p : Bool × Bool => (p.1 || p.2)).comp (m0.prodMk hg)) measurable_const) hu))).1 b
    filter_upwards [a',b',ae_Q hξ] with x a b hx
    obtain ⟨s1,s2⟩ := fr_spec hx
    change g (zsh 1 (Dz x)) = _ at a
    rw [s2,s1.2.2,a]
    exact kp_step _ _ _ _ d _ b

lemma three_sum (p q v w o z s r : Bool) (h : (q ^^ (v ^^ w)) = r) :
    (z ^^ (((!p || (q ^^ s)) ^^ o)) ^^ (w ^^ (s && ((p == false) ^^ q)))) =
      (((p || q) ^^ (r ^^ !s)) ^^ ((o ^^ z) ^^ (v ^^ (s && q)))) := by
  subst h
  revert p q v w o z s; decide

/-- **Lemma 8**, for one law: η is of type A1 and no repeated lift of η or of its exchange has type 0. -/
theorem lemma_eight (h : Gd ξ) (c : Clean (Palm ξ)) (t : TypeA false (Palm ξ)) : Ck ξ 2 := by
  have hT : TypeT ξ := by
    rcases arrow_of_clean h c with a | a | a | a
    · exact absurd a.1.1 t.1
    · exact absurd a.1.2.1 t.2.2
    · exact a.2
    · exact absurd a.1.1 t.1
  have hη := h.palm
  have hηM := hη.1
  have m : Measurable cpl := measurable_cpl'
  obtain ⟨ξ',x1,x2,x3⟩ := exists_ergodic_lift hη.cpl.1 hη.cpl.2
  obtain ⟨ζ',y1,y2,y3⟩ := exists_ergodic_lift x1 x2
  have no : ¬ Type0 ζ' := c 2 ζ' ⟨y1,y2⟩ (.inr (by change Palm (Palm ζ') = _; rw [y3,x3]))
  obtain ⟨f0,⟨g,hg,g1⟩,f2⟩ := id t
  -- Step 1
  obtain ⟨h1,mh,e1⟩ := (one_a_chi h.1 h.2 t.1 false).1 hT.2.1
  obtain ⟨r,hr⟩ := inv_const hη.2 (g := fun y => (g y ^^ (h1 y ^^ h1 (zsh 1 y))))
    (meas_xor hg (meas_xor mh (mh.comp (measurable_zsh 1)))) (by
      filter_upwards [g1,e1] with y a b
      rw [one_one,a,b]
      generalize chi false y = p; generalize g y = q; generalize h1 y = s; generalize h1 (zsh 1 y) = v
      revert p q s v; decide)
  -- Step 2
  have fp' : ¬ Cob (Palm ξ') neg := by rw [x3,cpl_neg]; exact f0
  have noQ' : ¬ QQ ((Palm ξ).map cpl) := fun k => f2 ((cpl_chi (η := Palm ξ) false).1 k.cob)
  have hP' : TypeP ξ' := by
    refine ⟨(one_a_neg x1 x2 fp').2 (.inr ?_),fun k => noQ' ?_,fun k => noQ' ?_⟩
    · rw [x3,cpl_chi]; exact ⟨g,hg,g1⟩
    · rw [← x3]; exact (one_a_chi x1 x2 fp' _).1 k
    · rw [← x3]; exact (one_a_chi x1 x2 fp' _).1 k
  obtain ⟨q',hq',l',i',c'⟩ := lift_char y1 y2 (y3.symm ▸ hP') no
  rw [y3] at l' c'
  have g2 : ∀ᵐ y ∂Palm ξ', ∀ d : Bool, (!d ^^ g (cpl (zsh 1 y))) =
      (chi false y ^^ (d ^^ g (cpl y))) := by
    rw [x3]
    have e : ∀ᵐ y ∂(Palm ξ).map cpl, g (cpl (zsh 1 y)) = (chi false (cpl y) ^^ g (cpl y)) := by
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
  obtain ⟨s,k,hk,k1⟩ := lift_step (G := fun d y => (d ^^ g (cpl y))) x1 x2 fp'
    (fun d => meas_xor measurable_const (hg.comp m)) g2 hq' l' c'
  rw [x3] at k1
  have k2 := ae_of_ae_map m.aemeasurable k1
  have k3 : ∀ᵐ y ∂Palm ξ, k (cpl (zsh 2 y)) = ((!y 0 || (g y ^^ s)) ^^ k (cpl y)) := by
    filter_upwards [k2] with y b
    change k (cpl (zsh 2 y)) = _ at b
    rw [b,cpl_cpl]
    change ((!y 0 || (false ^^ g y ^^ s)) ^^ _) = _
    rw [Bool.false_xor]
  have hk' : Measurable fun y => k (cpl y) := hk.comp m
  -- Steps 3 and 4
  refine four_clock h.1 hg (u := fun y => ((k (cpl y) ^^ k (cpl (zsh 1 y))) ^^ (h1 y ^^ (s && g y))))
    (meas_xor (meas_xor hk' (hk'.comp (measurable_zsh 1))) (meas_xor mh
      ((measurable_of_countable fun p => (s && p)).comp hg))) (r ^^ !s) g1 ?_
  filter_upwards [k3,hr,g1] with y a b c
  rw [one_one,a,c]
  exact (congrArg (· ^^ _) rfl).trans (three_sum _ _ _ _ _ _ s r b)

/-- **Lemma 8.** If ν is not ergodic, then for almost every component η of type A1 each ergodic lift of η
has the eigenvalue i. -/
theorem lemma_eight_ae (hn : ¬ Ergodic (zsh 1) nu) : ∀ᵐ ω ∂nu, TypeA false (Kp ω) →
    ∀ ξ, Gd ξ → Palm ξ = Kp ω → Ev ξ (om 2) := by
  filter_upwards [FL.lemma_three hn] with ω c t ξ g e
  have := MX.prob g.1
  exact (ev_iff g.2 2).2 (lemma_eight g (e ▸ c) (e ▸ t))

#print axioms lemma_eight_ae
end Kol.Eb
