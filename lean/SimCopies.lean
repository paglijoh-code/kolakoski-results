import SimStage
import RankPlace

/-! simultaneous-losses: marked copies of the chosen gap change both exterior letters. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v w L T K s g h p : ℕ}

/-- What the jump gives at one gap 1221 and one precision r. -/
structure Turn (M u r : ℕ) : Prop where
  five : 5 ≤ u
  gap : V M u
  isD : IsD u
  far : Far r u (u+4)
  top : ¬ Far (r+1) u (u+4)
  force : ∀ o, 1 ≤ o → o ≤ 3 → ∃ Y, Forced M r Y u o
  prev : ∃ w, 4 ≤ w ∧ V M w ∧ IsD w ∧ right^[2] w = u ∧ ¬ Far (r+2) w (w+4)

lemma far_bound (h : ¬ Far r a b) : ∃ N, ∀ c ≥ N, ¬ At r a b c := by
  unfold Far at h
  push Not at h
  exact h

section
variable (G : Good Strong M)
include G

/-- The letters around a gap 1221 give the parity of its predecessor. -/
lemma arms (v : V M w) (d : IsD w) : k (right^[2] w-1) = w.bodd ∧
    k (right^[2] w+4) = !w.bodd := by
  have t := bodd_mod (v.steps G d).2.1
  have e := (v.next G).edge G
  have r : right^[2] w = P (right w)+1 := rfl
  constructor
  · rw [r,Nat.add_sub_cancel,k_P,t]
  · have o : right^[2] w+4 = P (right w+4)-1 := e.symm
    rw [o,SQ.k_pred_P (by omega),← t,bodd_mod (show (right w+4)%2 = right w%2 by omega)]

variable (A : ¬ Supply 3 3)
include A

/-- A late marked copy keeps neither exterior letter. -/
theorem Turn.change (R : Rows Strong B) (h : Turn M u r) : ∃ Y, ∀ y ≥ Y, V M y → IsD y →
    phs r y = phs r u → k (y-1) ≠ k (u-1) ∧ k (y+4) ≠ k (u+4) := by
  obtain ⟨w,w4,vw,dw,rfl,nf⟩ := h.prev
  obtain ⟨N,hN⟩ := far_bound nf
  obtain ⟨Z,hZ⟩ := V.backs A R 2 (N+4)
  refine ⟨Z,fun y hy vy dy e => ?_⟩
  obtain ⟨c,lc,vc,rfl⟩ := hZ y hy vy
  have dc := vc.back_two G dy
  have a := arms G vw dw
  have b := arms G vc dc
  have ne : c.bodd ≠ w.bodd := by
    intro q
    refine hN c (by omega) (at_D dw dc (itin _ _ _ fun s hs => ?_))
    have g1 := right_far' c 2
    have g2 := right_far' w 2
    match s with
    | 0 => exact q
    | 1 =>
      exact (bodd_mod (vc.steps G dc).2.1).trans (q.trans (bodd_mod (vw.steps G dw).2.1).symm)
    | s+2 =>
      rw [iterate_add_apply _ s 2,iterate_add_apply _ s 2]
      exact itin_par (by omega) (by omega) e (by omega)
  rw [a.1,a.2,b.1,b.2]
  exact ⟨ne,fun q => ne (Bool.not_inj q)⟩

/-- Every late cut with the r bits of an interior cut lies at that place of a marked copy, and
that copy has both exterior letters changed. -/
theorem Turn.lands (R : Rows Strong B) (h : Turn M u r) : ∃ Y, ∀ y ≥ Y, ∀ o, 1 ≤ o → o ≤ 3 →
    phs r y = phs r (u+o) → ∃ e, y = e+o ∧ IsD e ∧ At r u (u+4) e ∧ k (e-1) ≠ k (u-1) ∧
      k (e+4) ≠ k (u+4) := by
  obtain ⟨Y,hY⟩ := h.change G A R
  obtain ⟨Y1,h1⟩ := h.force 1 le_rfl (by omega)
  obtain ⟨Y2,h2⟩ := h.force 2 (by omega) (by omega)
  obtain ⟨Y3,h3⟩ := h.force 3 (by omega) le_rfl
  refine ⟨Y+Y1+Y2+Y3+4,fun y hy o o1 o3 e => ?_⟩
  obtain ⟨g,vg,dg,rfl⟩ : ∃ e, V M e ∧ IsD e ∧ y = e+o := by
    have c : o = 1 ∨ o = 2 ∨ o = 3 := by omega
    rcases c with rfl | rfl | rfl
    · exact h1 y (by omega) e
    · exact h2 y (by omega) e
    · exact h3 y (by omega) e
  have b : phs r g = phs r u := by
    refine Kol.Place.back (n := o) ?_ e
    have t := congrArg (List.take o) ((seg_D' dg).trans (seg_D' h.isD).symm)
    rwa [PL.seg_take (by omega),PL.seg_take (by omega)] at t
  exact ⟨g,rfl,dg,at_D h.isD dg b,hY g (by omega) vg dg b⟩

/-- No recurrent record at precision r crosses the left boundary. -/
theorem Turn.no_left (R : Rows Strong B) (h : Turn M u r) (xu : x < u) (uz : u < z) :
    ¬ Far r x z := by
  intro f
  have := h.five
  obtain ⟨Y,hY⟩ := h.lands G A R
  obtain ⟨c,l,t⟩ := f.sub (x := u-1) (z := u+1) (by omega) (by omega) (by omega) Y
  have b := (t.sub (x := u+1) (z := u+1) (by omega) le_rfl le_rfl).bits
  have l0 := t.letter (x := u-1) le_rfl (by omega)
  rw [show c+(u+1-(u-1)) = c+2 by omega] at b
  rw [Nat.sub_self,Nat.add_zero] at l0
  obtain ⟨e,o,_,_,n,_⟩ := hY (c+2) (by omega) 1 le_rfl (by omega) b
  exact n (by rw [show e-1 = c by omega]; exact l0)

/-- Nor the right boundary. -/
theorem Turn.no_right (R : Rows Strong B) (h : Turn M u r) (xu : x < u+4) (uz : u+4 < z) :
    ¬ Far r x z := by
  intro f
  obtain ⟨Y,hY⟩ := h.lands G A R
  obtain ⟨c,l,t⟩ := f.sub (x := u+3) (z := u+5) (by omega) (by omega) (by omega) Y
  have l0 := t.letter (x := u+4) (by omega) (by omega)
  rw [show c+(u+4-(u+3)) = c+1 by omega] at l0
  obtain ⟨e,o,_,_,_,n⟩ := hY c l 3 (by omega) le_rfl t.bits
  exact n (by rw [show e+4 = c+1 by omega]; exact l0)

/-- At the next precision the three interior cuts all stop recurring. -/
theorem Turn.bare (R : Rows Strong B) (h : Turn M u r) (o1 : 1 ≤ i) (o3 : i ≤ 3) :
    ¬ Far (r+1) (u+i) (u+i) := by
  intro f
  obtain ⟨Y,hY⟩ := h.lands G A R
  refine h.top fun N => ?_
  obtain ⟨c,l,t⟩ := f (N+Y+4)
  obtain ⟨e,rfl,de,p,_⟩ := hY c (by omega) i o1 o3 (truncBits (Nat.le_succ r) t.bits)
  refine ⟨e,by omega,at_D h.isD de (Kol.Place.back (n := i) ?_ t.bits)⟩
  have t := (p.sub (x := u) (z := u+i) le_rfl (by omega) (by omega)).word
  rwa [Nat.sub_self,Nat.add_zero,Nat.add_sub_cancel_left] at t

/-- And so do the four sites. -/
theorem Turn.site (R : Rows Strong B) (h : Turn M u r) (i4 : i < 4) :
    ¬ Far (r+1) (u+i) (u+i+1) := by
  intro f
  by_cases o : i = 0
  · subst o
    exact h.bare G A R (i := 1) le_rfl (by omega) (f.sub (by omega) le_rfl (by omega))
  · exact h.bare G A R (i := i) (by omega) (by omega) (f.sub le_rfl le_rfl (by omega))

omit A in
/-- The sites next to the gap have strong supply. -/
lemma V.sides (v : V M u) : Strong (u-1) u ∧ Strong (u+4) (u+5) := by
  have s := shape_pos (show Shape u (u+4) from v.shape G)
  obtain ⟨a,a',b',n,l,p⟩ := v
  have q := shape_pos (show Shape u a' from (run_on G n l p 0).2.2)
  subst q
  have w1 := G.long n.1 l
  have w2 := G.long n.2.1 (by have := n.2.2.1; omega)
  exact ⟨n.1.2.2.1.sub (by omega) (by omega) le_rfl,
    n.2.1.2.2.1.sub le_rfl (by omega) (by omega)⟩

/-- The two pairs of sites straddling the ends are minimal losses at precision r. -/
theorem Turn.pairs (R : Rows Strong B) (h : Turn M u r) :
    (¬ Far r (u-1) (u+1) ∧ Far r (u-1) u ∧ Far r u (u+1)) ∧
    ¬ Far r (u+3) (u+5) ∧ Far r (u+3) (u+4) ∧ Far r (u+4) (u+5) := by
  have := h.five
  obtain ⟨s1,s2⟩ := h.gap.sides G
  exact ⟨⟨h.no_left G A R (by omega) (by omega),Strong.far s1 (by omega) r,
    h.far.sub le_rfl (by omega) (by omega)⟩,h.no_right G A R (by omega) (by omega),
    h.far.sub (by omega) (by omega) le_rfl,Strong.far s2 (by omega) r⟩

/-- Such gaps occur arbitrarily late, at arbitrarily large even precision. -/
theorem turns (R : Rows Strong B) {wd m : List Bool} (hr : Recur wd m) (no : ¬ Deep wd m)
    (K : ℕ) : ∃ u ≥ K, ∃ s ≥ K, Turn M u (2*s) := by
  obtain ⟨u,lu,s,ls,v,d,f,n,o,w⟩ := jump G A R hr no (K+5)
  exact ⟨u,by omega,s,by omega,by omega,v,d,f,n,o,w⟩
end

#print axioms Turn.pairs
#print axioms Turn.site
#print axioms turns
end Kol.Pairs
