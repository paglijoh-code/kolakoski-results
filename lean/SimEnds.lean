import SimCopies
import LossGap

/-! simultaneous-losses: the ordinary words, their two end losses, and why these differ. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n N M B i j u v w L T K s g h p : ℕ}

lemma left_monotone (j : ℕ) : Monotone (left^[j]) :=
  Monotone.iterate (fun _ _ l => Nat.sub_le_sub_right (P_mono l) 1) j

lemma right_strict (l : x < y) (j : ℕ) : right^[j] x < right^[j] y :=
  StrictMono.iterate (f := right) (fun _ _ l => Nat.succ_lt_succ (P_strictMono l)) j l

/-- A late ordinary copy of a pad comes from a late marked copy of its source. -/
lemma decode_late (hx : 3 ≤ x) (xz : x ≤ z) (r q N : ℕ) : ∃ Y, ∀ y ≥ Y,
    At q (left^[r] x) (right^[r] z) y → ∃ c ≥ N, left^[r] c = y ∧ At (q+r) x z c ∧
      right^[r] (c+(z-x)) = y+(right^[r] z-left^[r] x) := by
  refine ⟨left^[r] (N+3)+1,fun y hy t => ?_⟩
  obtain ⟨c,_,rfl,p⟩ := full_at hx xz r q (Or.inl (by omega)) t
  have lc : N+3 < c := by
    by_contra! g
    have := left_monotone r g
    omega
  exact ⟨c,by omega,rfl,p,(pads_copy hx xz (by omega) r p).2⟩

lemma letter_iff (h : ∀ i < j, (right^[i] x).bodd = (right^[i] y).bodd) :
    k (right^[j] x) = k (right^[j] y) ↔ k x = k y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih fun i hi => h i (by omega),iterate_succ_apply',iterate_succ_apply']
    show k (P _+1) = k (P _+1) ↔ _
    rw [after_letter,after_letter,h j (Nat.lt_succ_self j)]
    cases k (right^[j] x) <;> cases k (right^[j] y) <;> cases (right^[j] y).bodd <;> decide

lemma letter_iff' (hx : 3 ≤ x) (hy : 3 ≤ y)
    (h : ∀ i < j, (left^[i] x).bodd = (left^[i] y).bodd) :
    k (left^[j] x-1) = k (left^[j] y-1) ↔ k (x-1) = k (y-1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih fun i hi => h i (by omega),iterate_succ_apply',iterate_succ_apply']
    show k (P _-1-1) = k (P _-1-1) ↔ _
    have := left3' hx j
    have := left3' hy j
    rw [Nat.sub_sub,Nat.sub_sub,before_letter (by omega),before_letter (by omega),
      h j (Nat.lt_succ_self j)]
    cases k (left^[j] x-1) <;> cases k (left^[j] y-1) <;> cases (left^[j] y).bodd <;> decide

/-- The two loss words, the changes at every late copy, and the shape of the source. -/
structure Both (u r : ℕ) : Prop where
  word : seg u (u+4) = [false,true,true,false]
  paired : ∀ s, (right^[2*s+1] u).bodd = (right^[2*s] u).bodd
  wide : left^[r] u+2*r ≤ right^[r] (u+4)
  recur : Far 0 (left^[r] u) (right^[r] (u+4))
  copies : ∃ Y, ∀ y ≥ Y, At 0 (left^[r] u) (right^[r] (u+4)) y →
    k (y-1) ≠ k (left^[r] u-1) ∧
    k (y+(right^[r] (u+4)-left^[r] u)) ≠ k (right^[r] (u+4)) ∧
    y.bodd ≠ (left^[r] u).bodd
  losses : ∃ c d, Loss (left^[r] u-1) c ∧ Loss d (right^[r] (u+4)+1) ∧
    right^[r] u < c ∧ c ≤ right^[r] (u+1) ∧ left^[r] (u+3) ≤ d ∧ d < left^[r] (u+4) ∧
    (3 ≤ r → seg (left^[r] u-1) c ≠ seg d (right^[r] (u+4)+1))

section
variable (G : Good Strong M)
include G

omit G in
lemma Turn.after (h : Turn M u r) (t : At r u (u+4) e) (e5 : 5 ≤ e) :
    (k (left^[r] e-1) = k (left^[r] u-1) ↔ k (e-1) = k (u-1)) ∧
    (k (right^[r] (e+4)) = k (right^[r] (u+4)) ↔ k (e+4) = k (u+4)) := by
  have := h.five
  have b := (t.sub (x := u+4) (z := u+4) (by omega) le_rfl le_rfl).bits
  rw [Nat.add_sub_cancel_left] at b
  exact ⟨letter_iff' (by omega) (by omega) fun i hi =>
      itin_par' (by omega) (by omega) t.bits hi,
    letter_iff fun i hi => itin_par (by omega) (by omega) b hi⟩

variable (A : ¬ Supply 3 3)
include A

theorem Turn.copies (R : Rows Strong B) (h : Turn M u r) :
    ∃ Y, ∀ y ≥ Y, At 0 (left^[r] u) (right^[r] (u+4)) y →
      k (y-1) ≠ k (left^[r] u-1) ∧
      k (y+(right^[r] (u+4)-left^[r] u)) ≠ k (right^[r] (u+4)) ∧
      y.bodd ≠ (left^[r] u).bodd := by
  have u5 := h.five
  obtain ⟨Y,hY⟩ := h.lands G A R
  obtain ⟨N,hN⟩ := far_bound h.top
  obtain ⟨Z,hZ⟩ := decode_late (show 3 ≤ u by omega) (Nat.le_add_right u 4) r 0 (Y+5)
  obtain ⟨Z',hZ'⟩ := decode_late (show 3 ≤ u by omega) (Nat.le_add_right u 4) r 1 N
  refine ⟨Z+Z',fun y hy t => ?_⟩
  obtain ⟨c,lc,rfl,p,e⟩ := hZ y (by omega) t
  rw [Nat.zero_add] at p
  rw [Nat.add_sub_cancel_left] at e
  have b := (p.sub (x := u+1) (z := u+1) (by omega) le_rfl (by omega)).bits
  rw [Nat.add_sub_cancel_left] at b
  obtain ⟨g,o,_,_,n1,n2⟩ := hY (c+1) (by omega) 1 le_rfl (by omega) b
  obtain rfl : c = g := by omega
  obtain ⟨i1,i2⟩ := h.after p (by omega)
  refine ⟨fun q => n1 (i1.1 q),fun q => n2 (i2.1 (by rw [e]; exact q)),fun q => ?_⟩
  obtain ⟨c',lc',_,p',_⟩ := hZ' _ (by omega) (⟨t.word,by
    change [(left^[r] c).bodd] = [(left^[r] u).bodd]; rw [q]⟩ : At 1 (left^[r] u) (right^[r] (u+4)) (left^[r] c))
  exact hN c' lc' (by rwa [Nat.add_comm r 1])

/-- The word that runs from one site before the pad to the pad of the first gap site. -/
theorem Turn.first_loss (R : Rows Strong B) (h : Turn M u r) :
    ¬ Far 0 (left^[r] u-1) (right^[r] (u+1)) := by
  intro f
  have u5 := h.five
  obtain ⟨Y,hY⟩ := h.lands G A R
  obtain ⟨Z,hZ⟩ := decode_late (show 3 ≤ u by omega) (Nat.le_add_right u 1) r 0 (Y+5)
  have a5 := left_iter_ge (show 3 ≤ u by omega) r
  have w := pads_le (Nat.le_add_right u 1) r
  obtain ⟨y,ly,t⟩ := f (Z+1)
  have t' := t.sub (x := left^[r] u) (z := right^[r] (u+1)) (by omega) w le_rfl
  have l0 := t.letter (x := left^[r] u-1) le_rfl (by omega)
  rw [show y+(left^[r] u-(left^[r] u-1)) = y+1 by omega] at t'
  rw [Nat.sub_self,Nat.add_zero] at l0
  obtain ⟨c,lc,ec,p,_⟩ := hZ _ (by omega) t'
  rw [Nat.zero_add] at p
  have b := (p.sub (x := u+1) (z := u+1) (by omega) le_rfl le_rfl).bits
  rw [Nat.add_sub_cancel_left] at b
  obtain ⟨g,o,_,pg,n1,_⟩ := hY (c+1) (by omega) 1 le_rfl (by omega) b
  obtain rfl : c = g := by omega
  exact n1 ((h.after pg (by omega)).1.1 (by rw [ec,Nat.add_sub_cancel]; exact l0))

/-- The word that runs from the pad of the last gap site to one site after the pad. -/
theorem Turn.last_loss (R : Rows Strong B) (h : Turn M u r) :
    ¬ Far 0 (left^[r] (u+3)) (right^[r] (u+4)+1) := by
  intro f
  have u5 := h.five
  obtain ⟨Y,hY⟩ := h.lands G A R
  obtain ⟨Z,hZ⟩ := decode_late (show 3 ≤ u+3 by omega) (show u+3 ≤ u+4 by omega) r 0 (Y+8)
  have w := pads_le (show u+3 ≤ u+4 by omega) r
  obtain ⟨y,ly,t⟩ := f Z
  have l0 := t.letter (x := right^[r] (u+4)) w (Nat.lt_succ_self _)
  obtain ⟨c,lc,ec,p,e⟩ := hZ _ ly (t.sub le_rfl w (Nat.le_succ _) |> fun s => by
    rwa [Nat.sub_self,Nat.add_zero] at s)
  rw [Nat.zero_add] at p
  rw [show u+4-(u+3) = 1 by omega] at e
  obtain ⟨g,o,_,pg,_,n2⟩ := hY c (by omega) 3 (by omega) le_rfl p.bits
  refine n2 ((h.after pg (by omega)).2.1 ?_)
  rw [show g+4 = c+1 by omega,e]
  exact l0

omit A in
/-- Two steps put the ends of a gap 1221 nine letters apart. -/
lemma nine (v : V M u) (d : IsD u) : P (P (u+4)) = P (P u)+9 := by
  have e : P (right u+4) = P (right u)+6 := by
    rcases (v.steps G d).1 with ⟨_,X⟩ | ⟨_,X⟩
    · exact X.2.2.2
    · exact X.2.2.2
  have r : right u = P u+1 := rfl
  have d4 := d.2.2.2
  have s1 : P (P u+1) = P (P u)+val (k (P u)) := P_succ _
  have s2 : P (P u+5+1) = P (P u+5)+val (k (P u+5)) := P_succ _
  have k2 : k (P u+5) = !u.bodd := by
    rw [show P u+5 = P (u+4)-1 by omega,SQ.k_pred_P (by omega),
      bodd_mod (show (u+4)%2 = u%2 by omega)]
  rw [k_P] at s1
  rw [k2] at s2
  rw [r,show P u+1+4 = P u+5 by omega] at e
  have t : val u.bodd+val (!u.bodd) = 3 := by cases u.bodd <;> rfl
  rw [d4]
  change P (P u+5+1) = _
  omega

/-- Everything the note asserts about one placement. -/
theorem Turn.both (R : Rows Strong B) (h : Turn M u r) : Both u r := by
  have u5 := h.five
  have a5 := left_iter_ge (show 3 ≤ u by omega) r
  have m1 := right_mono (show u ≤ u+1 by omega) r
  have m2 := right_mono (show u+1 ≤ u+4 by omega) r
  have m3 := left_monotone r (show u ≤ u+3 by omega)
  have m4 : left^[r] (u+3) < left^[r] (u+4) := left_iter_mono (by omega) (by omega) r
  have o1 := own_margin (show 3 ≤ u by omega) r
  have o4 := own_margin (show 3 ≤ u+4 by omega) r
  have rec0 : Far 0 (left^[r] u) (right^[r] (u+4)) :=
    (full_far (by omega) (Nat.le_add_right u 4) r 0).2 (by rw [Nat.zero_add]; exact h.far)
  obtain ⟨s1,s2⟩ := h.gap.sides G
  have p1 : Far 0 (left^[r] (u-1)) (right^[r] u) :=
    (full_far (by omega) (Nat.sub_le u 1) r 0).2 (Strong.far s1 (Nat.sub_le u 1) _)
  have p2 : Far 0 (left^[r] (u+4)) (right^[r] (u+5)) :=
    (full_far (by omega) (show u+4 ≤ u+5 by omega) r 0).2 (Strong.far s2 (by omega) _)
  have q1 : left^[r] (u-1) < left^[r] u := left_iter_mono (by omega) (by omega) r
  have q2 : right^[r] (u+4) < right^[r] (u+5) := right_strict (by omega) r
  refine ⟨seg_D' h.isD,fun s => ?_,by omega,rec0,h.copies G A R,?_⟩
  · rw [iterate_succ_apply']
    exact bodd_mod ((h.gap.iter G _).steps G (h.gap.even G h.isD s)).2.1
  classical
  have e1 : ∃ c, left^[r] u-1 < c ∧ ¬ Far 0 (left^[r] u-1) c :=
    ⟨right^[r] (u+1),by omega,h.first_loss G A R⟩
  have e2 : ∃ t, 0 < t ∧ ¬ Far 0 (right^[r] (u+4)+1-t) (right^[r] (u+4)+1) :=
    ⟨right^[r] (u+4)+1-left^[r] (u+3),by omega,by
      rw [show right^[r] (u+4)+1-(right^[r] (u+4)+1-left^[r] (u+3)) = left^[r] (u+3) by omega]
      exact h.last_loss G A R⟩
  obtain ⟨c0,c1⟩ := Nat.find_spec e1
  have c2 := Nat.find_min' e1 ⟨show left^[r] u-1 < right^[r] (u+1) by omega,h.first_loss G A R⟩
  have c3 := fun m => Nat.find_min e1 (m := m)
  obtain ⟨t0,t1⟩ := Nat.find_spec e2
  have t2 : Nat.find e2 ≤ right^[r] (u+4)+1-left^[r] (u+3) := Nat.find_min' e2 ⟨by omega,by
      rw [show right^[r] (u+4)+1-(right^[r] (u+4)+1-left^[r] (u+3)) = left^[r] (u+3) by omega]
      exact h.last_loss G A R⟩
  have t3 := fun m => Nat.find_min e2 (m := m)
  generalize Nat.find e1 = c at c0 c1 c2 c3
  generalize Nat.find e2 = t at t0 t1 t2 t3
  have cu : right^[r] u < c := by
    by_contra! g
    exact c1 (p1.sub (by omega) (by omega) g)
  have dl : right^[r] (u+4)+1-t < left^[r] (u+4) := by
    by_contra! g
    exact t1 (p2.sub g (by omega) (by omega))
  refine ⟨c,right^[r] (u+4)+1-t,⟨c0,c1,?_,?_⟩,⟨by omega,t1,?_,?_⟩,cu,c2,by omega,dl,
    fun r3 e => ?_⟩
  · rw [Nat.sub_add_cancel (by omega)]
    exact rec0.sub le_rfl (by omega) (by omega)
  · have := c3 (c-1) (by omega)
    push Not at this
    exact this (by omega)
  · by_cases o : t = 1
    · subst o
      rw [Nat.add_sub_cancel]; exact far_self _
    · have := t3 (t-1) (by omega)
      push Not at this
      have := this (by omega)
      rwa [show right^[r] (u+4)+1-(t-1) = right^[r] (u+4)+1-t+1 by omega] at this
  · rw [Nat.add_sub_cancel]
    exact rec0.sub (by omega) (by omega) le_rfl
  · -- equal words put a copy of the pad of cut u at the pad of cut u+4
    have len := congrArg List.length e
    rw [length_seg,length_seg] at len
    have t : At 0 (left^[r] u-1) c (right^[r] (u+4)+1-t) :=
      ⟨by rw [show right^[r] (u+4)+1-t+(c-(left^[r] u-1)) = right^[r] (u+4)+1 by omega]
          exact e.symm,rfl⟩
    have t' := t.sub (x := left^[r] u) (z := right^[r] u) (by omega) (by omega) cu.le
    obtain ⟨x,x1,ex,p⟩ := full_at (by omega) le_rfl r 0 (Or.inl (by omega)) t'
    rw [Nat.zero_add] at p
    have x4 : u+3 < x := by
      by_contra! g
      have := left_monotone r g
      omega
    have ee := (pads_copy (by omega) le_rfl (by omega) r (show At (0+r) u u x by
      rw [Nat.zero_add]; exact p)).2
    rw [Nat.sub_self,Nat.add_zero] at ee
    have x5 : x ≤ u+4 := by
      by_contra! g
      have := right_strict g r
      omega
    obtain rfl : x = u+4 := by omega
    have b := truncBits r3 p.bits
    change [_,_,_] = [_,_,_] at b
    have b3 : (P (P (u+4))).bodd = (P (P u)).bodd :=
      (List.cons.inj (List.cons.inj (List.cons.inj b).2).2).1
    rw [nine G h.gap h.isD,Nat.bodd_add] at b3
    revert b3
    cases (P (P u)).bodd <;> decide

/-- Each interior bare cut and each site of the gap has a minimal loss inside its next pad. -/
theorem Turn.next_age (R : Rows Strong B) (h : Turn M u r) (o1 : 1 ≤ i) (o3 : i ≤ 3) :
    ∃ c d, left^[r+1] (u+i) ≤ c ∧ d ≤ right^[r+1] (u+i) ∧ Loss c d := by
  have := h.five
  have m := own_margin (show 3 ≤ u+i by omega) (r+1)
  refine has_loss (by omega) fun f => h.bare G A R o1 o3 ?_
  have := (full_far (show 3 ≤ u+i by omega) le_rfl (r+1) 0).1 f
  rwa [Nat.zero_add] at this
end

#print axioms Turn.both
#print axioms Turn.next_age
end Kol.Pairs
