import EbClass

/-! equal-types-phases, Section 6: exits and nonexits.

A law θ of type T is an exit if its lifts have type P and a nonexit if they have type T. The class d
is that of ±y₀, with the sign that alternates. -/
namespace Kol.Eb
open Kol.TT Kol.TZ Kol.FG Kol.FL Kol.Od Set MeasureTheory Filter Topology
open Kol.OM (cpl cpl_cpl Dz_cpl)
variable {ξ η θ : Law}

lemma _root_.Kol.FL.Clean.up (c : Clean (Palm ξ)) (k : Gd ξ) : Clean ξ := fun j ζ g h => by
  refine c (j+1) ζ g (.inl ?_)
  rw [Function.iterate_succ_apply']
  rcases h with h | h <;> rw [h]
  exact DZ.Ray.palm_cpl k.1
lemma _root_.Kol.FL.Clean.cpl (c : Clean η) : Clean (η.map cpl) := fun j ζ g h => by
  refine c j ζ g ?_
  rcases h with h | h
  · exact .inr h
  · rw [map_cpl_cpl] at h; exact .inl h

lemma _root_.Kol.FL.TypeP.cpl (t : TypeP η) : TypeP (η.map cpl) :=
  ⟨cpl_neg.2 t.1,fun h => t.2.2 ((cpl_chi _).1 h),fun h => t.2.1 ((cpl_chi _).1 h)⟩
lemma _root_.Kol.FL.TypeT.cpl (t : TypeT η) : TypeT (η.map cpl) :=
  ⟨cpl_neg.2 t.1,(cpl_chi _).2 t.2.2,(cpl_chi _).2 t.2.1⟩

/-- A law of type P: one of its lifts has type A1. -/
lemma p_data (k : Gd ξ) (c : Clean ξ) (t : TypeP ξ) : ∃ p : (ℤ → Bool) → Bool, Measurable p ∧
    (∀ᵐ y ∂ξ, p (zsh 1 y) = !p y) ∧ ∃ i, Cob ξ (psi p i) := by
  obtain ⟨ζ,m,e,r⟩ := exists_ergodic_lift k.1 k.2
  have := lift_char m e (r.symm ▸ t) (c 1 ζ ⟨m,e⟩ (.inl r))
  rwa [r] at this

/-- For a law of type T with a lift of type T both functions ψ are coboundaries. -/
lemma t_data (k : Gd ξ) (h : TypeT (Palm ξ)) (t : TypeT ξ) : ∃ p : (ℤ → Bool) → Bool, Measurable p ∧
    (∀ᵐ y ∂Palm ξ, p (zsh 1 y) = !p y) ∧ ∀ i, Cob (Palm ξ) (psi p i) := by
  obtain ⟨q,mq,q1,q2⟩ := lock_letter k.1 k.2 (locked_iff.2 h.1)
  have b := (one_b k.1 mq q1).2
  exact ⟨q,mq,q2,fun i => (b i).1 (by cases i; exacts [t.2.1,t.2.2])⟩

lemma alt_eq {p : (ℤ → Bool) → Bool} (mp : Measurable p) (a : ∀ᵐ y ∂θ, p (zsh 1 y) = !p y) (i : Bool) :
    Cz θ fun y => sn (p y == i) :=
  cz_alt ((measurable_of_countable fun b : Bool => b == i).comp mp) (a.mono fun y h => by
    rw [h]; cases p y <;> cases i <;> rfl)

lemma fin_d (b p : Bool) : 2*kp ((b == false) && (p == true))+vq b = sn p*vq b := by revert b p; decide
lemma fin_one (b p i i' c : Bool) (h : (c ^^ i') = i) :
    sn (p == i)+(2*kp ((b == false) && (p == i))+2*kp (((!b) == false) && ((c ^^ p) == i'))) = 1 := by
  subst h; revert b p i' c; decide
lemma fin_sn (b p i i' c : Bool) (h : (c ^^ i') ≠ i) :
    sn (p == i)+(2*kp ((b == false) && (p == i))+2*kp (((!b) == false) && ((c ^^ p) == i'))) = sn b := by
  revert b p i i' c; decide

/-- **(ii)**: for a nonexit d = w. -/
theorem class_ii {p : (ℤ → Bool) → Bool} (c : Cob θ (psi p true)) :
    (Cz θ fun y => sn (p y)*vq (y 0)) ↔ Wq θ := by
  have a := cz_double c
  constructor
  · intro h
    refine (h.add a.neg).congr (.of_forall fun y => ?_)
    rw [← fin_d (y 0) (p y)]; exact add_neg_cancel_comm _ _
  · intro h
    exact (a.add h).congr (.of_forall fun y => fin_d (y 0) (p y))

/-- **(iii)**: for an exit one of w and d is 0. -/
theorem class_iii (k : Gd ξ) (c : Clean ξ) (t : TypeP ξ) (L : Locked (Palm ξ)) : Wq (Palm ξ) ∨
    ∃ p : (ℤ → Bool) → Bool, Measurable p ∧ (∀ᵐ y ∂Palm ξ, p (zsh 1 y) = !p y) ∧
      Cz (Palm ξ) fun y => sn (p y)*vq (y 0) := by
  obtain ⟨p,mp,a,i,h⟩ := p_data k c t
  obtain ⟨p',mp',a',i',h'⟩ := p_data k.cpl c.cpl t.cpl
  have h2 : Cob ξ fun y => psi p' i' (cpl y) := (cob_cpl (measurable_psi mp' i')).1 h'
  have a2 : ∀ᵐ y ∂ξ, p' (cpl (zsh 1 y)) = !p' (cpl y) := ae_of_ae_map measurable_cpl'.aemeasurable a'
  obtain ⟨b,hb⟩ := two_alt k.2 mp (mp'.comp measurable_cpl') a a2
  have s := (alt_eq mp a i).add ((cz_double h).add (cz_double h2))
  by_cases q : (b ^^ i') = i
  · left
    refine (class_i k L).1 (s.congr (hb.mono fun y e => ?_))
    have e : p' (cpl y) = (b ^^ p y) := e
    rw [← fin_one (y 0) (p y) i i' b q,← e]; rfl
  · right
    have s' : Cz ξ fun y => sn (y 0) := s.congr (hb.mono fun y e => by
      have e : p' (cpl y) = (b ^^ p y) := e
      rw [← fin_sn (y 0) (p y) i i' b q,← e]; rfl)
    obtain ⟨r,mr,r1,r2⟩ := lock_letter k.1 k.2 L
    refine ⟨r,mr,r2,(cz_runs k mr r1 r2 ((measurable_of_countable sn).comp (measurable_pi_apply 0)) s').congr
      ((ae_Xs k.palm.1).mono fun y hy => ?_)⟩
    have z := Dz_zero (lf (r y) y)
    rw [Dz_lf hy,lf_zero hy] at z
    change sn (lf (r y) y 0)+(if y 0 = true then sn (lf (r y) y (0+1)) else 0) = _
    rw [lf_zero hy]
    rw [zero_add]
    generalize lf (r y) y 1 = u at z
    generalize r y = v at z
    rw [z]; clear z; revert u v; decide

lemma fin_z (b p e c : Bool) :
    2*kp ((b == false) && (p == e))+2*kp (((!b) == false) && ((c ^^ p) == (c ^^ e))) + sn (p == e) = 1 := by
  revert b p e c; decide
lemma fin_w (b p c : Bool) : sn (c ^^ p)*vq (!b)+(sn (c ^^ p)+2*kp ((b == false) && (p == !c))) = -vq b := by
  revert b p c; decide

/-- A nonexit with w ≠ 0 and without the eigenvalue i: the complementary law is an exit with w = 0. -/
theorem class_z (k : Gd ξ) (h : TypeT (Palm ξ)) (t : TypeT ξ) (w : ¬ Wq (Palm ξ)) (n : ¬ Ck (Palm ξ) 2)
    {ζ : Law} (g : Gd ζ) (r : Palm ζ = (Palm ξ).map cpl) (c' : Clean (Palm ξ)) : TypeP ζ ∧ Wq (Palm ζ) := by
  have g' := k.palm
  have c0 : Clean (Palm ζ) := by rw [r]; exact c'.cpl
  have c := c0.up g
  obtain ⟨p,mp,a,hp⟩ := t_data k h t
  have back : ∀ {q : (ℤ → Bool) → Bool}, Measurable q → (∀ᵐ y ∂Palm ζ, q (zsh 1 y) = !q y) →
      ∃ b, ∀ᵐ y ∂Palm ξ, q (cpl y) = (b ^^ p y) := fun {q} mq e => by
    rw [r] at e
    exact two_alt g'.2 mp (mq.comp measurable_cpl') a (ae_of_ae_map measurable_cpl'.aemeasurable e)
  have h2 : TypeT (Palm ζ) := by rw [r]; exact h.cpl
  have tP : TypeP ζ := by
    have ar := arrow_of_clean g c0
    rcases ar with u | u | u | u
    · exact absurd h2.2.1 u.1.2.1
    · exact absurd h2.1 u.1.1
    · exact absurd h2.1 u.1.1
    · refine u.2.resolve_right fun tT => n ?_
      obtain ⟨q,mq,e,hq⟩ := t_data g h2 tT
      obtain ⟨b,hb⟩ := back mq e
      have hq1 := hq (b ^^ true)
      rw [r] at hq1
      have hq2 : Cob (Palm ξ) fun y => psi q (b ^^ true) (cpl y) := (cob_cpl (measurable_psi mq _)).1 hq1
      refine (((cz_double (hp true)).add (cz_double hq2)).add (alt_eq mp a true)).congr
        (hb.mono fun y e => ?_)
      rw [← fin_z (y 0) (p y) true b,← e]; rfl
  refine ⟨tP,(class_iii g c tP (locked_iff.2 h2.1)).resolve_right ?_⟩
  rintro ⟨q,mq,e,hq⟩
  obtain ⟨b,hb⟩ := back mq e
  rw [r] at hq
  have h3 := hq.cpl
  have alt : Cz (Palm ξ) fun y => sn (b ^^ p y) :=
    cz_alt ((measurable_of_countable fun u : Bool => b ^^ u).comp mp) (a.mono fun y e => by
      rw [e]; cases b <;> cases p y <;> rfl)
  refine w ((h3.add (alt.add (cz_double (hp (!b))))).neg.congr (hb.mono fun y e => ?_))
  have := fin_w (y 0) (p y) b
  rw [← e] at this
  rw [← neg_neg (vq (y 0)),← this]; congr 2; rw [e]; rfl

#print axioms class_ii
#print axioms class_iii
#print axioms class_z
end Kol.Eb
