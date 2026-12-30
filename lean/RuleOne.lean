import EbEight

/-! rule-modulo-eight, Theorem 1(b): if Dekking's law is not ergodic, the alternating letter sums
of almost every free component obey a rule modulo 8.

The proof here uses no groups. It follows a clock modulo 4 through three derivatives. -/
namespace Kol.Ru
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Eb Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
open Kol.DZ.Ray (palm_cpl)
variable {ξ η θ : Law} {n : ℕ}

/-- A letter as a residue. -/
def vz (n : ℕ) (b : Bool) : ZMod (2^n) := (val b : ZMod (2^n))

lemma meas2 {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] [Countable β] [Countable γ] [MeasurableSingletonClass β]
    [MeasurableSingletonClass γ] (F : β → γ → δ) {f : α → β} {g : α → γ} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun x => F (f x) (g x) :=
  (measurable_of_countable fun p : β × γ => F p.1 p.2).comp (hf.prodMk hg)

/-- A sum along the run that starts at site 0. -/
lemma run_add (hξ : ξ ∈ MX) {f ψ : (ℤ → Bool) → ZMod (2^n)}
    (h : ∀ᵐ x ∂ξ, f (zsh 1 x) = f x+ψ x) :
    ∀ᵐ x ∂mB ξ, f (fr x) = f x+(ψ x+if x 0 = x 1 then ψ (zsh 1 x) else 0) := by
  refine (base_ae hξ).2 ?_
  filter_upwards [h,(mp_zsh hξ 1).quasiMeasurePreserving.ae h] with x a b _
  rw [one_one] at b
  rw [fr_eq]
  split_ifs with e
  · rw [b,a,add_assoc]
  · rw [a,add_zero]

lemma lf_same {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) : (lf c y 0 = lf c y 1) ↔ y 0 = true := by
  have := Dz_zero (lf c y)
  rw [Dz_lf h] at this
  rw [this,decide_eq_true_iff]

lemma lf_next {y : ℤ → Bool} (h : y ∈ Xs) (c : Bool) (e : y 0 = true) : zsh 1 (lf c y) 0 = c := by
  rw [lf_one h,chi,e]; cases c <;> rfl

/-- A function on a free law that changes its sign under the shift is a constant of order 2. -/
lemma anti_const (g : Gd η) (hf : ¬ Cob η neg) {r : (ℤ → Bool) → ZMod (2^n)} (mr : Measurable r)
    (h : ∀ᵐ y ∂η, r (zsh 1 y) = -r y) : ∃ c, 2*c = 0 ∧ ∀ᵐ y ∂η, r y = c := by
  classical
  have := MX.prob g.1
  have mp : Measurable fun y => min (r y).val (-r y).val :=
    (measurable_of_countable fun t : ZMod (2^n) => min t.val (-t).val).comp mr
  obtain ⟨c,hc⟩ := g.2.ae_eq_const_of_ae_eq_comp₀ mp.nullMeasurable (by
    filter_upwards [h] with y a
    change min (r (zsh 1 y)).val (-r (zsh 1 y)).val = _
    rw [a,neg_neg,min_comm])
  have k : ∀ᵐ y ∂η, r y = (c : ZMod (2^n)) ∨ -r y = (c : ZMod (2^n)) := by
    filter_upwards [hc] with y a
    have a : min (r y).val (-r y).val = c := a
    rcases min_choice (r y).val (-r y).val with b | b
    · left; rw [← a,b,ZMod.natCast_zmod_val]
    · right; rw [← a,b,ZMod.natCast_zmod_val]
  by_cases z : 2*(c : ZMod (2^n)) = 0
  · refine ⟨c,z,k.mono fun y a => a.elim id fun a => ?_⟩
    rw [← neg_neg (r y),a]
    exact neg_eq_of_add_eq_zero_left (by rw [← two_mul,z])
  · refine absurd ⟨fun y => decide (r y = c),(measurable_of_countable fun t => decide (t = (c:ZMod (2^n)))).comp mr,?_⟩ hf
    filter_upwards [k,h] with y a b
    have nz : ¬ (-(c:ZMod (2^n)) = c) := fun e => z (by rw [two_mul]; nth_rw 1 [← e]; exact neg_add_cancel _)
    rw [b]
    rcases a with a | a
    · rw [a]; simp [neg,nz]
    · have a' : r y = -c := by rw [← a,neg_neg]
      rw [a']; simp [neg,nz]

/-- Step A: a clock modulo 4 on a lift of a free law. -/
lemma step_a (hκ : Gd ξ) (hf : ¬ Cob (Palm ξ) neg) (c : Ck ξ 2) :
    ∃ (f : (ℤ → Bool) → ZMod (2^2)) (r : ZMod (2^2)), Measurable f ∧ 2*r = 0 ∧
      ∀ᵐ z ∂Palm ξ, f (zsh 1 z) = f z+(vz 2 (z 0)+r) := by
  obtain ⟨a,ma,ha⟩ := c
  have mF := fun c => ma.comp (measurable_lf c)
  have hX := ae_Xs (MX.palm_mem hκ.1)
  have h := run_add (ψ := fun _ => 1) hκ.1 ha
  have m : MeasurableSet {x : ℤ → Bool | a (fr x) = a x+(1+if x 0 = x 1 then 1 else 0)} :=
    measurableSet_eq_fun (ma.comp measurable_fr) (meas2 (·+·) ma (meas2 (·+·) measurable_const
      (Measurable.ite (measurableSet_two (· = ·) 0 1) measurable_const measurable_const)))
  have h := (half hκ.1 hκ.2 (fun l => hf (locked_iff.1 l)) m).1 h
  have h : ∀ᵐ z ∂Palm ξ, ∀ c, a (lf (!c) (zsh 1 z)) = a (lf c z)+vz 2 (z 0) := by
    filter_upwards [h,hX] with z b hz c
    have b := b c
    rw [fr_lf hz] at b
    rw [b]
    congr 1
    by_cases e : z 0 = true
    · rw [ite_eq_left ((lf_same hz c).2 e),e]; decide
    · rw [ite_eq_right fun x => e ((lf_same hz c).1 x),Bool.eq_false_of_not_eq_true e]; decide
  obtain ⟨r,r2,hr⟩ := anti_const hκ.palm hf (r := fun z => a (lf true z)-a (lf false z))
    (meas2 (·-·) (mF true) (mF false)) (by
      filter_upwards [h] with z b
      rw [show lf true (zsh 1 z) = lf (!false) (zsh 1 z) from rfl,b false,
        show lf false (zsh 1 z) = lf (!true) (zsh 1 z) from rfl,b true]
      ring)
  refine ⟨fun z => a (lf false z),r,mF false,r2,?_⟩
  filter_upwards [h,hr] with z b c
  rw [show lf false (zsh 1 z) = lf (!true) (zsh 1 z) from rfl,b true,← c]
  ring

/-- Twice a residue modulo 4 is a residue modulo 8. -/
def dbl (t : ZMod (2^2)) : ZMod (2^3) := 2*(t.val : ZMod (2^3))
lemma dbl_add : ∀ s t, dbl (s+t) = dbl s+dbl t := by decide
/-- The sign of a letter: -1 for the letter 1 and 1 for the letter 2. -/
def sg (q : Bool) : ZMod (2^3) := if q then 1 else -1

lemma dbl_run : ∀ r : ZMod (2^2), 2*r = 0 → ∃ κ : ZMod (2^3), κ*κ = 1 ∧ ∀ p q : Bool,
    dbl ((vz 2 q+r)+if p = true then (vz 2 q+r) else 0) = vz 3 p*(κ+sg q) := by decide

/-- Step B: from a locked law to its derivative. -/
lemma step_b (g : Gd θ) (L : Cob (Palm θ) neg) {f : (ℤ → Bool) → ZMod (2^2)} {r : ZMod (2^2)}
    (mf : Measurable f) (r2 : 2*r = 0) (hf : ∀ᵐ z ∂θ, f (zsh 1 z) = f z+(vz 2 (z 0)+r)) :
    ∃ (h : (ℤ → Bool) → ZMod (2^3)) (q : (ℤ → Bool) → Bool) (κ : ZMod (2^3)), Measurable h ∧
      Measurable q ∧ κ*κ = 1 ∧ (∀ᵐ x ∂Palm θ, q (zsh 1 x) = !q x) ∧
      ∀ᵐ x ∂Palm θ, h (zsh 1 x) = h x+vz 3 (x 0)*(κ+sg (q x)) := by
  obtain ⟨q,mq,q0,q1⟩ := lock_letter g.1 g.2 (locked_iff.2 L)
  obtain ⟨κ,κ2,hκ⟩ := dbl_run r r2
  have mg := (measurable_of_countable dbl).comp (mf.comp (measurable_sec mq))
  have mv : Measurable fun x : ℤ → Bool => vz 3 (x 0)*(κ+sg (q x)) :=
    meas2 (fun a b => vz 3 a*(κ+sg b)) (meas_at 0) mq
  refine ⟨_,q,κ,mg,mq,κ2,q1,(palm_ae (measurableSet_eq_fun (mg.comp (measurable_zsh 1)) (meas2 (·+·) mg mv))).2 ?_⟩
  have hQ := ae_Q g.1
  filter_upwards [run_add g.1 hf,q0,(base_mp g.1).quasiMeasurePreserving.ae q0,hQ,
    (base_mp g.1).quasiMeasurePreserving.ae hQ] with x a b b' c c'
  dsimp only [Function.comp_apply]
  rw [← (fr_spec c).2,← b',← b,lf_Dz c,lf_Dz c',a,dbl_add,← hκ,Dz_zero]
  congr 2
  by_cases e : x 0 = x 1
  · rw [ite_eq_left e,ite_eq_left (decide_eq_true e)]
    have : zsh 1 x 0 = x 0 := by rw [e]; rfl
    rw [this]
  · rw [ite_eq_right e,ite_eq_right (by simpa using e)]

/-- The finite check of Step C. -/
lemma c_check : ∀ (κ : ZMod (2^3)) (p q : Bool), κ*κ = 1 →
    κ*((vz 3 false*(κ+sg q)+if p = true then vz 3 false*(κ+sg (!q)) else 0)-
      (vz 3 true*(κ+sg (!q))+if p = true then vz 3 true*(κ+sg q) else 0)-
      3*(if (!q ^^ !p) = true then 1 else 0)-3*(if q = true then 1 else 0)) = -vz 3 p-3*κ := by decide

/-- Step C: from the lift of a free law without the coboundary χ₁ to this law. -/
lemma step_c (g : Gd ξ) (hf : ¬ Cob (Palm ξ) neg) (h1 : ¬ Cob (Palm ξ) (chi false))
    {h : (ℤ → Bool) → ZMod (2^3)} {q : (ℤ → Bool) → Bool} {κ : ZMod (2^3)} (mh : Measurable h)
    (mq : Measurable q) (κ2 : κ*κ = 1) (e : ∀ᵐ x ∂ξ, q (zsh 1 x) = !q x)
    (a : ∀ᵐ x ∂ξ, h (zsh 1 x) = h x+vz 3 (x 0)*(κ+sg (q x))) :
    ∃ (G : (ℤ → Bool) → ZMod (2^3)) (c : ZMod (2^3)), Measurable G ∧
      ∀ᵐ y ∂Palm ξ, G (zsh 1 y) = -G y-vz 3 (y 0)+c := by
  have hX := ae_Xs (MX.palm_mem g.1)
  have ms := measurableSet_two (· = ·) 0 1
  have m1 : ∀ᵐ x ∂mB ξ, h (fr x) = h x+(vz 3 (x 0)*(κ+sg (q x))+
      if x 0 = x 1 then vz 3 (x 0)*(κ+sg (!q x)) else 0) := by
    filter_upwards [run_add g.1 a,(base_ae g.1).2 (e.mono fun _ h _ => h)] with x b c
    rw [b]
    congr 2
    by_cases i : x 0 = x 1
    · rw [ite_eq_left i,ite_eq_left i,c]
      have : zsh 1 x 0 = x 0 := by rw [i]; rfl
      rw [this]
    · rw [ite_eq_right i,ite_eq_right i]
  have m2 : ∀ᵐ x ∂mB ξ, q (fr x) = (q x ^^ !Dz x 0) := by
    refine (base_ae g.1).2 ?_
    filter_upwards [e,(mp_zsh g.1 1).quasiMeasurePreserving.ae e] with x b c _
    rw [one_one] at c
    rw [fr_eq,Dz_zero]
    by_cases i : x 0 = x 1
    · rw [ite_eq_left i,c,b,decide_eq_true i]; simp
    · rw [ite_eq_right i,b,decide_eq_false i]; simp
  have hl : ¬ Locked (Palm ξ) := fun l => hf (locked_iff.1 l)
  have w : ∀ b : Bool, Measurable fun x : ℤ → Bool => vz 3 (x 0)*(κ+sg (b ^^ q x)) := fun b =>
    meas2 (fun a c => vz 3 a*(κ+sg (b ^^ c))) (meas_at 0) mq
  have m1 := (half g.1 g.2 hl (measurableSet_eq_fun (mh.comp measurable_fr) (meas2 (·+·) mh
    (meas2 (·+·) (by simpa using w false) (Measurable.ite ms (by simpa using w true) measurable_const))))).1 m1
  have m2 := (half g.1 g.2 hl (measurableSet_eq_fun (mq.comp measurable_fr)
    (meas_xor mq (meas_not ((meas_at 0).comp measurable_Dz))))).1 m2
  have m1 : ∀ᵐ y ∂Palm ξ, ∀ c, h (lf (!c) (zsh 1 y)) = h (lf c y)+(vz 3 c*(κ+sg (q (lf c y)))+
      if y 0 = true then vz 3 c*(κ+sg (!q (lf c y))) else 0) := by
    filter_upwards [m1,hX] with y b hy c
    have b : h (fr (lf c y)) = _ := b c
    rw [fr_lf hy,lf_zero hy] at b
    rw [b]
    simp only [← lf_same hy c,lf_zero hy]
  have m2 : ∀ᵐ y ∂Palm ξ, ∀ c, q (lf (!c) (zsh 1 y)) = (q (lf c y) ^^ !y 0) := by
    filter_upwards [m2,hX] with y b hy c
    have b : q (fr (lf c y)) = (q (lf c y) ^^ !Dz (lf c y) 0) := b c
    rwa [fr_lf hy,Dz_lf hy] at b
  have mQ := fun c => mq.comp (measurable_lf c)
  have mH := fun c => mh.comp (measurable_lf c)
  obtain ⟨s,hs⟩ := inv_const g.palm.2 (g := fun y => (q (lf true y) ^^ q (lf false y)))
    (meas_xor (mQ true) (mQ false)) (by
      filter_upwards [m2] with y b
      have b1 := b false
      have b2 := b true
      rw [Bool.not_false] at b1
      rw [Bool.not_true] at b2
      rw [b1,b2]
      generalize q (lf true y) = u; generalize q (lf false y) = v; generalize y 0 = p
      revert u v p; decide)
  have st : s = true := by
    by_contra st
    have st := Bool.eq_false_of_not_eq_true st
    subst st
    refine h1 ⟨_,mQ false,?_⟩
    filter_upwards [m2,hs] with y b c
    have b2 := b true
    rw [Bool.not_true] at b2
    change q (lf false (zsh 1 y)) = (chi false y ^^ q (lf false y))
    rw [b2,chi]
    revert c
    generalize q (lf true y) = u; generalize q (lf false y) = v; generalize y 0 = p
    revert u v p; decide
  subst st
  refine ⟨fun y => κ*(h (lf true y)-h (lf false y)-3*(if q (lf false y) = true then 1 else 0)),-3*κ,
    meas2 (fun a b => κ*(a-3*(if b = true then 1 else 0))) (meas2 (·-·) (mH true) (mH false)) (mQ false),?_⟩
  filter_upwards [m1,m2,hs] with y a b c
  have a1 := a false
  have a2 := a true
  have b2 := b true
  rw [Bool.not_false] at a1
  rw [Bool.not_true] at a2 b2
  have c' : q (lf true y) = !q (lf false y) := by
    revert c
    generalize q (lf true y) = u; generalize q (lf false y) = v
    revert u v; decide
  rw [a1,a2,b2,c',Bool.not_not]
  have k := c_check κ (y 0) (q (lf false y)) κ2
  linear_combination k

/-- **Theorem 1(b)** for type A2, in a stronger form with one step. -/
theorem rule_A2 (g : Gd η) (c : Clean η) (t : TypeA true η) :
    ∃ (G : (ℤ → Bool) → ZMod (2^3)) (c : ZMod (2^3)), Measurable G ∧
      ∀ᵐ y ∂η, G (zsh 1 y) = -G y-vz 3 (y 0)+c := by
  obtain ⟨ξ,x1,x2,x3⟩ := exists_ergodic_lift g.1 g.2
  have gξ : Gd ξ := ⟨x1,x2⟩
  have P : TypeP ξ := by
    rcases arrow_of_clean gξ (x3 ▸ c) with a | a | a | a <;> rw [x3] at a
    · exact absurd a.1.1 t.1
    · exact a.2
    · exact absurd t.2.1 a.1.2.2
    · exact absurd a.1.1 t.1
  have cξ : ∀ k ζ, Gd ζ → Palm^[k+1] ζ = ξ → ¬ Type0 ζ := fun k ζ z e =>
    c (k+2) ζ z (.inl (by rw [Function.iterate_succ_apply',e,x3]))
  obtain ⟨θ,gθ,eθ,Aθ⟩ : ∃ θ, Gd θ ∧ Palm θ = ξ ∧ TypeA false θ := by
    obtain ⟨θ,y1,y2,y3⟩ := exists_ergodic_lift x1 x2
    have gθ : Gd θ := ⟨y1,y2⟩
    have cl : Clean (Palm θ) := fun k ζ z e => by
      rcases e with e | e
      · exact c (k+1) ζ z (.inl (by rw [Function.iterate_succ_apply',e,y3,x3]))
      · refine c (k+1) ζ z (.inl ?_)
        rw [Function.iterate_succ_apply',e,y3,palm_cpl x1,x3]
    rcases arrow_of_clean gθ cl with a | a | a | a <;> rw [y3] at a
    · rcases a.2 with a | a
      · exact ⟨θ,gθ,y3,a⟩
      · refine ⟨θ.map cpl,gθ.cpl,by rw [palm_cpl y1,y3],?_,?_,?_⟩
        · rw [cpl_neg]; exact a.1
        · rw [cpl_chi]; exact a.2.1
        · rw [cpl_chi]; exact a.2.2
    · exact absurd P.1 a.1.1
    · exact absurd P.1 a.1.1
    · exact absurd a.1.2.1 P.2.1
  obtain ⟨κ,z1,z2,z3⟩ := exists_ergodic_lift gθ.1 gθ.2
  have cθ : Clean θ := fun k ζ z e => by
    refine c (k+2) ζ z (.inl ?_)
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rcases e with e | e
    · rw [e,eθ,x3]
    · rw [e,palm_cpl gθ.1,eθ,x3]
  have ck := lemma_eight ⟨z1,z2⟩ (z3.symm ▸ cθ) (z3.symm ▸ Aθ)
  obtain ⟨f,r,mf,r2,hf⟩ := step_a ⟨z1,z2⟩ (by rw [z3]; exact Aθ.1) ck
  rw [z3] at hf
  obtain ⟨h,q,κ,mh,mq,κ2,e,a⟩ := step_b gθ (by rw [eθ]; exact P.1) mf r2 hf
  rw [eθ] at e a
  have := step_c gξ (by rw [x3]; exact t.1) (by rw [x3]; exact t.2.2) mh mq κ2 e a
  rwa [x3] at this

#print axioms rule_A2

end Kol.Ru
