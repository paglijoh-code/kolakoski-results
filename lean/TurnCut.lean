import TurnTest

/-! # Marked returns along even-site paths: turns and bare cuts (results/returns/path-turns) -/
namespace Kol.Turns
open List Function Kol.Pairs Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
open Kol.EndsTest Kol.RO Kol.FC Kol.MR
open Kol.Stop (Elig G turn go turn_iff G_go G_mem G_lt exactly_one letter_left)

variable {M N B K a b c d e v x y z : ℕ}

/-- Site y stands in a double 11. -/
abbrev Double (y : ℕ) := k (y-1) = false ∧ (k (y-2) = false ∨ k y = false)

/-! ## Bare cuts from a wider supplied interval -/

lemma strong_of (h : ∀ r, Far r a b) (ab : a ≤ b) : Strong a b := (far_strong ab).mp h
lemma far_of (h : Strong a b) (ab : a ≤ b) (r : ℕ) : Far r a b := (far_strong ab).mpr h r

/-- An odd cut is recovered from the change 12 at its image. -/
lemma cut_odd (c2 : 2 ≤ c) (o : c.bodd = true) (w : k (P c-2) = false)
    (s : Strong (P c-2) (P c) ∨ Strong (P c-1) (P c+1)) : Strong c c := by
  have pc : P 2 ≤ P c := P_mono c2
  have p2 : P 2 = 3 := by decide
  have l1 : k (P c-1) = false := by rw [SQ.k_pred_P (by omega),o]; rfl
  have l0 : k (P c) = true := by rw [k_P,o]
  have t : Strong (P c-1) (P c+1) := by
    rcases s with s | s
    · refine strong_of (fun r m => ?_) (by omega)
      obtain ⟨u,l,h⟩ := far_of s (by omega) r m
      have a0 := h.letter le_rfl (by omega)
      have a1 := h.letter (x := P c-1) (by omega) (by omega)
      rw [Nat.sub_self,Nat.add_zero,w] at a0
      rw [show P c-1-(P c-2) = 1 by omega,l1] at a1
      have a2 : k (u+2) = true := by
        rcases no_111 u with q | q | q
        · rw [a0] at q; exact Bool.noConfusion q
        · rw [a1] at q; exact Bool.noConfusion q
        · exact q
      have g := h.right (by omega) (by rw [show P c-(P c-2) = 2 by omega,a2,l0])
      exact ⟨_,by omega,g.sub (by omega) (by omega) le_rfl⟩
    · exact s
  have a := P_lt_succ c
  refine strong_of (fun r => ?_) le_rfl
  refine (((far_reduce (r := r) (by omega) (by omega) (⟨by omega,by omega,by omega,fun i h => ?_⟩ :
    Decoded (P c-1) (P c+1) c c)).2.mp (far_of t (by omega) r))).weaken (Nat.le_succ r)
  have := P_lt_iff.mpr h
  omega

/-- An even cut is recovered from the change 21 at its image. -/
lemma cut_even (c2 : 2 ≤ c) (o : c.bodd = false) (w : k (P c+1) = false)
    (s : Strong (P c-1) (P c+1) ∨ Strong (P c) (P c+2)) : Strong c c := by
  have pc : P 2 ≤ P c := P_mono c2
  have p2 : P 2 = 3 := by decide
  have l1 : k (P c-1) = true := by rw [SQ.k_pred_P (by omega),o]; rfl
  have l0 : k (P c) = false := by rw [k_P,o]
  have t : Strong (P c-1) (P c+1) := by
    rcases s with s | s
    · exact s
    · refine strong_of (fun r m => ?_) (by omega)
      obtain ⟨u,l,h⟩ := far_of s (by omega) r (m+1)
      have a0 := h.letter le_rfl (by omega)
      have a1 := h.letter (x := P c+1) (by omega) (by omega)
      rw [Nat.sub_self,Nat.add_zero,l0] at a0
      rw [Nat.add_sub_cancel_left,w] at a1
      have a2 : k (u-1) = true := by
        rcases no_111 (u-1) with q | q | q
        · exact q
        · rw [Nat.sub_add_cancel (by omega),a0] at q; exact Bool.noConfusion q
        · rw [show u-1+2 = u+1 by omega,a1] at q; exact Bool.noConfusion q
      have g := h.left (by omega) (by omega) (by omega) (a2.trans l1.symm)
      exact ⟨_,by omega,g.sub le_rfl (by omega) (by omega)⟩
  have a := P_lt_succ c
  refine strong_of (fun r => ?_) le_rfl
  refine (((far_reduce (r := r) (by omega) (by omega) (⟨by omega,by omega,by omega,fun i h => ?_⟩ :
    Decoded (P c-1) (P c+1) c c)).2.mp (far_of t (by omega) r))).weaken (Nat.le_succ r)
  have := P_lt_iff.mpr h
  omega

/-- A supplied site that is not maximal has a supplied two-site extension. -/
lemma widen_or (y4 : 5 ≤ y) (s : Site y) (no : ¬ Mx Strong (y-1) y) :
    Strong (y-2) y ∨ Strong (y-1) (y+1) := by
  by_contra! w
  refine no ⟨by omega,by omega,s,fun u v _ l r g => ?_⟩
  constructor
  · by_contra n
    exact w.1 (g.sub (by omega) (by omega) r)
  · by_contra n
    exact w.2 (g.sub l (by omega) (by omega))

lemma widen (R : Rows Strong B) : ∃ N, ∀ y ≥ N, Site y →
    Strong (y-2) y ∨ Strong (y-1) (y+1) := by
  by_cases A : Supply 3 3
  · obtain ⟨Z,h⟩ := all_late A 2
    exact ⟨Z+2,fun y l _ => Or.inl (h _ _ (by omega) (by omega) (by omega))⟩
  · obtain ⟨Z,h⟩ := roots A sup_strong R
    refine ⟨Z+5,fun y l s => widen_or (by omega) s fun m => ?_⟩
    have := h (y-1) ⟨y,m,by omega⟩
    omega

/-! ## Turns -/

/-- What a turn at e, y with y unsupplied looks like: y is a singleton in D = 1221 and the two sites
outside have strong supply. -/
structure Fail (e y : ℕ) : Prop where
  single : k (y-1) = false ∧ k (y-2) = true ∧ k y = true
  left : turn e = false → seg (y-4) y = [false,true,true,false] ∧
    seg y (y+2) = [true,false] ∧ Strong y (y+2)
  right : turn e = true → seg (y-1) (y+3) = [false,true,true,false] ∧
    seg (y-3) (y-1) = [false,true] ∧ Strong (y-3) (y-1)

lemma two_word {p q : Bool} : seg x (x+2) = [p,q] ↔ k x = p ∧ k (x+1) = q := by
  rw [seg_cons (by omega),seg_cons (by omega),seg_self]
  simp only [List.cons.injEq,and_true]

section
variable (H : Good Strong M)
include H

lemma Gp.go_first (h : Gp M b) (o : b%2 = 1) : right (b+1) = right b+1 := by
  have := ((h.table H).2.2.1 o).1
  show P (b+1)+1 = P b+1+1
  omega

lemma Gp.go_last (h : Gp M b) : left (b+4) = right b+4 := by
  have := (h.table H).1
  show P (b+4)-1 = P b+1+4
  omega

/-- At a turn without supply the second gap is D. -/
lemma Gp.fail (h : Gp M b) (E : Elig e) (lo : b < e) (hi : e ≤ b+4) (no : ¬ Site (G e))
    (t : turn e ≠ turn (G e)) : Fail e (G e) := by
  have g := h.next H
  have g' := g.next H
  have r : right b = P b+1 := rfl
  have pb := le_P b
  have p4 := (h.table H).1
  obtain ⟨b4,-,s,s'⟩ := h.ends
  have D : IsD (right b) := by
    by_contra w
    rcases (g.table H).2.2.2 with ⟨d,_⟩ | ⟨_,d⟩
    · exact w d
    · exact t.elim (by
        have e3 : (right (right (right b)))%2 = (right (right b))%2 := by
          rcases (g'.table H).2.2.2 with ⟨_,x⟩ | ⟨x,_⟩
          · exact x
          · exact absurd d x
        have Y := G_mem E
        rcases h.stay H E lo hi no with ⟨-,o,o',u,v⟩ | ⟨-,o,o',u,v⟩
        · rw [v] at Y ⊢
          have o2 := ((g.first H).mp Y).2
          rw [u,(to_right Y).mpr]
          rw [g.go_first H o']
          exact (g'.first H).mpr ⟨o2,by omega⟩
        · rw [v] at Y ⊢
          have o2 := ((g.last H).mp Y).2
          rw [u,(to_left Y).mpr]
          rw [g.go_last H]
          exact (g'.last H).mpr ⟨o2,by omega⟩)
  rcases h.stay H E lo hi no with ⟨-,o,o',u,v⟩ | ⟨-,o,o',u,v⟩
  · obtain ⟨w0,w1,w2,w3⟩ := word_D D
    have pre : k (P b) = true := by rw [k_P]; exact bodd_odd o
    have pre' : k (P b-1) = false := by rw [SQ.k_pred_P (by omega),bodd_odd o]; rfl
    rw [v]
    refine ⟨⟨?_,?_,w1⟩,fun q => by rw [u] at q; exact Bool.noConfusion q,fun _ => ⟨?_,?_,?_⟩⟩
    · rw [Nat.add_sub_cancel]; exact w0
    · rw [show right b+1-2 = P b by omega]; exact pre
    · rw [Nat.add_sub_cancel]; exact four.mpr ⟨w0,w1,w2,w3⟩
    · rw [show right b+1-3 = P b-1 by omega,show right b+1-1 = P b-1+2 by omega]
      exact two_word.mpr ⟨pre',by rw [Nat.sub_add_cancel (by omega)]; exact pre⟩
    · exact Strong.sub (s.pad (by omega) le_rfl) (by show P b-1 ≤ _; omega) (by omega)
        (by omega)
  · obtain ⟨w0,w1,w2,w3⟩ := word_D D
    have o4 : (b+4).bodd = false := bodd_even (by omega)
    have post : k (right b+4) = true := by
      rw [show right b+4 = P (b+4)-1 by omega,SQ.k_pred_P (by omega),o4]; rfl
    have post' : k (right b+4+1) = false := by
      rw [show right b+4+1 = P (b+4) by omega,k_P,o4]
    rw [v]
    refine ⟨⟨w3,w2,post⟩,fun _ => ⟨?_,two_word.mpr ⟨post,post'⟩,?_⟩,
      fun q => by rw [u] at q; exact Bool.noConfusion q⟩
    · rw [Nat.add_sub_cancel]; exact four.mpr ⟨w0,w1,w2,w3⟩
    · exact Strong.sub (s'.pad (by omega) le_rfl) (by show P (b+4)-1 ≤ _; omega) (by omega)
        (by show _ ≤ P (b+4)+1; omega)

end

/-- At a late turn where y = G(e) has no strong supply, y is a singleton in 1221 and the outside
two-site interval has strong supply. -/
theorem turn_fail (R : Rows Strong B) : ∃ N, ∀ e ≥ N, Elig e → turn e ≠ turn (G e) →
    ¬ Site (G e) → Fail e (G e) := by
  rcases cases_row R with h | ⟨A,M,H⟩
  · obtain ⟨Z,h⟩ := h 1
    refine ⟨Z+1,fun e l E _ no => (no ?_).elim⟩
    have := G_lt E
    exact h _ _ (by omega) (by omega) (by omega)
  · obtain ⟨N,hN⟩ := late_gap H A R 0
    refine ⟨N,fun e l E t no => ?_⟩
    obtain ⟨y,g,-,lo,hi⟩ := hN e l fun s => no (pass E s)
    exact (g.next H).fail H E lo hi no t

/-- At a late turn through a double 11 the site y has strong supply, and so has a bare cut at e. -/
theorem turn_double (R : Rows Strong B) : ∃ N, ∀ e ≥ N, Elig e → turn e ≠ turn (G e) →
    Double (G e) → Site (G e) ∧ (turn e = false → Strong (e-1) (e-1)) ∧
      (turn e = true → Strong e e) := by
  obtain ⟨N,hN⟩ := turn_fail R
  obtain ⟨Z,hZ⟩ := widen R
  refine ⟨N+Z,fun e l E t d => ?_⟩
  have s : Site (G e) := by
    by_contra no
    obtain ⟨-,a,b⟩ := (hN e (by omega) E t no).single
    rcases d.2 with q | q
    · rw [a] at q; exact Bool.noConfusion q
    · rw [b] at q; exact Bool.noConfusion q
  have w := hZ (G e) (by have := G_lt E; omega) s
  have e2 := E.two_lt
  have pe := le_P e
  refine ⟨s,fun u => ?_,fun u => ?_⟩
  · have o : (e-1).bodd = true := bodd_odd (by
      have := mod_of_bodd E.1; simp only [Bool.cond_false] at this; omega)
    have z : G e = P (e-1) := by
      have := P_succ (e-1)
      rw [Nat.sub_add_cancel (by omega),E.2.1] at this
      change P e = P (e-1)+1 at this
      rw [G_go u]; show P e-1 = _; omega
    rw [z] at w d
    refine cut_odd (by omega) o ?_ w
    rcases d.2 with q | q
    · exact q
    · rw [k_P,o] at q; exact Bool.noConfusion q
  · have z : G e = P e+1 := G_go u
    rw [z,show P e+1-2 = P e-1 by omega,Nat.add_sub_cancel] at w
    refine cut_even (by omega) E.1 ?_ w
    rcases d.2 with q | q
    · rw [z,show P e+1-2 = P e-1 by omega,SQ.k_pred_P (by omega),E.1] at q
      exact Bool.noConfusion q
    · rwa [z] at q

/-- Failures at turns occur arbitrarily late exactly when arbitrarily late sites lack strong
supply. -/
theorem fails_iff (R : Rows Strong B) :
    (∀ N, ∃ e ≥ N, Elig e ∧ turn e ≠ turn (G e) ∧ ¬ Site (G e)) ↔ ∀ N, ∃ e ≥ N, ¬ Site e := by
  constructor
  · intro h N
    obtain ⟨e,l,E,-,no⟩ := h N
    have := G_lt E
    exact ⟨G e,by omega,no⟩
  intro bad N
  rcases cases_row R with h | ⟨A,M,H⟩
  · obtain ⟨Z,h⟩ := h 1
    obtain ⟨e,l,no⟩ := bad (Z+1)
    exact (no (h _ _ (by omega) (by omega) (by omega))).elim
  obtain ⟨L,hL⟩ := late_gap H A R N
  obtain ⟨e,l,no⟩ := bad L
  obtain ⟨y,g,yN,-,-⟩ := hL e l no
  obtain ⟨v,vy,h,p,q,n⟩ := g.three H A
  have h1 := h.next H
  have h2 := h1.next H
  rcases Nat.mod_two_eq_zero_or_one v with o | o
  · have E := (h.last H).mpr ⟨o,by omega⟩
    have F := (h1.last H).mpr ⟨by omega,by omega⟩
    have t : turn (v+4) = false := (to_left E).mpr (by rw [h.go_last H]; exact F)
    have z : G (v+4) = right v+4 := (G_go t).trans (h.go_last H)
    refine ⟨v+4,by omega,E,?_,by rw [z]; exact h1.no A (by omega) le_rfl⟩
    rw [t,z]
    intro u
    have := (to_left F).mp u.symm
    rw [h1.go_last H] at this
    have := ((h2.last H).mp this).2
    omega
  · have E := (h.first H).mpr ⟨o,by omega⟩
    have F := (h1.first H).mpr ⟨by omega,by omega⟩
    have t : turn (v+1) = true := (to_right E).mpr (by rw [h.go_first H o]; exact F)
    have z : G (v+1) = right v+1 := (G_go t).trans (h.go_first H o)
    refine ⟨v+1,by omega,E,?_,by rw [z]; exact h1.no A (by omega) (by omega)⟩
    rw [t,z]
    intro u
    have := (to_right F).mp u.symm
    rw [h1.go_first H (by omega)] at this
    have := ((h2.first H).mp this).2
    omega

/-! ## Site 14, without the row bound -/

lemma maximal_of (s : Strong 13 14) (no : ¬ Strong 9 9) : Mx Strong 13 14 := by
  by_contra m
  refine no (cut_odd (c := 9) (by omega) (by decide) (by decide) ?_)
  exact widen_or (y := 14) (by omega) s m

/-- Given strong supply at site 14, bare cut 9 fails exactly when [13,14] is maximal. -/
theorem fourteen (s : Site 14) : ¬ Strong 9 9 ↔ Mx Strong 13 14 := by
  refine ⟨maximal_of s,fun m n => ?_⟩
  have p : Strong 13 15 := n.pad (by omega) le_rfl
  have := (m.2.2.2 13 15 (by omega) le_rfl (by omega) p).2
  omega

/-- If bare cut 9 fails, every accurate late copy of site 14 is the first 1 of 2112. -/
theorem copies_2112 (no : ¬ Strong 9 9) (s : Site 14) : ∃ r N, ∀ c ≥ N, At r 13 14 c →
    seg (c-1) (c+3) = [true,false,false,true] := by
  have m := maximal_of s no
  have n1 : ¬ Strong 12 14 := fun h => by
    have := (m.2.2.2 12 14 (by omega) (by omega) le_rfl h).1; omega
  have n2 : ¬ Strong 13 15 := fun h => by
    have := (m.2.2.2 13 15 (by omega) le_rfl (by omega) h).2; omega
  rw [← far_strong (by omega)] at n1 n2
  push Not at n1 n2
  obtain ⟨p,hp⟩ := n1
  obtain ⟨q,hq⟩ := n2
  unfold Far at hp hq
  push Not at hp hq
  obtain ⟨X,hX⟩ := hp
  obtain ⟨Y,hY⟩ := hq
  refine ⟨p+q,X+Y+1,fun c l h => ?_⟩
  have a0 : k c = false := by
    have := h.letter le_rfl (by omega)
    rw [Nat.sub_self,Nat.add_zero] at this
    exact this.trans (by decide)
  have a1 : k (c-1) = true := by
    cases t : k (c-1)
    · exact (hX (c-1) (by omega) ((h.weaken (Nat.le_add_right p q)).left (by omega) (by omega)
        (by omega) (t.trans (by decide)))).elim
    · rfl
  have a2 : k (c+1) = false := by
    cases t : k (c+1)
    · rfl
    · exact (hY c (by omega) ((h.weaken (Nat.le_add_left q p)).right (by omega)
        (t.trans (by decide)))).elim
  have a3 : k (c+2) = true := by
    rcases no_111 c with t | t | t
    · rw [a0] at t; exact Bool.noConfusion t
    · rw [a2] at t; exact Bool.noConfusion t
    · exact t
  rw [show c+3 = c-1+4 by omega]
  refine four.mpr ⟨a1,?_,?_,?_⟩
  · rwa [Nat.sub_add_cancel (by omega)]
  · rwa [show c-1+2 = c+1 by omega]
  · rwa [show c-1+3 = c+2 by omega]

/-- In that case the history 0 C(13) followed by the letter 2 occurs arbitrarily late at every
finite depth. -/
theorem exit_two (no : ¬ Strong 9 9) (s : Site 14) (q m : ℕ) :
    ∃ w ≥ m, phs (q+1) w = false :: phs q 13 ∧ k w = true := by
  obtain ⟨r,N,h⟩ := copies_2112 no s
  obtain ⟨c,l,g⟩ := far_of s (by omega) (r+q) (N+2*m+2)
  have w := four.mp ((show c+3 = c-1+4 by omega) ▸ h c (by omega) (g.weaken (Nat.le_add_right r q)))
  obtain ⟨w0,w1,w2,-⟩ := w
  rw [Nat.sub_add_cancel (by omega)] at w1
  rw [show c-1+2 = c+1 by omega] at w2
  obtain ⟨x,-,e⟩ := Kol.CX.boundary (a := c-1)
    (by rw [Nat.sub_add_cancel (by omega),w0,w1]; decide)
  rw [Nat.sub_add_cancel (by omega)] at e
  have b : x.bodd = false := by rw [← k_P,e]; exact w1
  have := double x
  refine ⟨x,by omega,?_,?_⟩
  · rw [phs_succ,b,e]
    exact congrArg _ (g.weaken (Nat.le_add_left q r)).bits
  · have a := P_lt_succ x
    refine two_at (x+1) rfl ?_
    by_contra n
    have : k (P (x+1)) = true := by rw [k_P,Nat.bodd_succ,b]; rfl
    have z : P (x+1) = c+1 := by have := P_next x; omega
    rw [z,w2] at this
    exact Bool.noConfusion this

/-- The other exit: the letter 1 after the same history at every depth would supply bare cut 9. -/
theorem exit_one (h : ∀ q m, ∃ w ≥ m, phs (q+1) w = false :: phs q 13 ∧ k w = false) :
    Strong 9 9 := by
  refine strong_of (fun r m => ?_) le_rfl
  obtain ⟨w,l,e,z⟩ := h r m
  refine ⟨w+1,by omega,by simp only [Nat.sub_self,Nat.add_zero,seg_self],?_⟩
  rw [phs_succ,List.cons.injEq] at e
  obtain ⟨b,e⟩ := e
  have p : P (w+1) = P w+1 := by rw [P_succ,z]; rfl
  have f : phs (r+1) (w+1) = phs (r+1) 9 := by
    rw [phs_succ,phs_succ,p,Nat.bodd_succ,b,show P 9 = 13+1 by decide,
      (Dek.phs_step_iff (by rw [k_P,b]; decide)).mpr e]
    rfl
  exact (At.weaken (a := 9) (b := 9) ⟨by simp only [Nat.sub_self,Nat.add_zero,seg_self],f⟩
    (Nat.le_succ r)).bits

/-- The first turn: 10, 14, 22, with choices L then R through a double 11. -/
theorem first_turn : turn 10 = false ∧ turn 14 = true ∧ Double 14 := by decide +kernel

#print axioms turn_fail
#print axioms turn_double
#print axioms fails_iff
#print axioms fourteen
#print axioms copies_2112
#print axioms exit_two
#print axioms exit_one
#print axioms first_turn
end Kol.Turns
