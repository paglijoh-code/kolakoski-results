import OrbFlip

/-! gap-orbits: two ages of one gap chain, and the three compared neighbourhoods. -/
namespace Kol.Pairs.Orb
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n m N M B i j t s u w v : ℕ}

/-- Finite form of the theorem. z has cut 0 at x, p at x₁, and q has cut 4 at x₂;
the cuts y, y₁ and y₂ carry the exchanged copies. -/
structure Level (m x y x₁ y₁ x₂ y₂ : ℕ) : Prop where
  z : Opp m x y
  p : Opp m x₁ y₁
  q : Opp m x₂ y₂
  mid : k x = true ∧ k (x+1) = true ∧ k (x+2) = false ∧ k (x+3) = false
  left : ∀ i < m, k (x₁-1-i) = k (x-1-i)
  right : ∀ i < m, k (x₂+i) = k (x+4+i)
  words : (k x₁ = false ∧ k (x₁+1) = true ∧ k (x₁+2) = true ∧ k (x₁+3) = false ∧
      k (x₂-3) = true ∧ k (x₂-2) = false ∧ k (x₂-1) = true) ∨
    (k x₁ = false ∧ k (x₁+1) = true ∧ k (x₁+2) = false ∧
      k (x₂-4) = true ∧ k (x₂-3) = false ∧ k (x₂-2) = false ∧ k (x₂-1) = true)

lemma mod_bodd {f : Bool} (h : x.bodd = f) : x%2 = if f then 1 else 0 := by
  rw [par_two] at h
  rcases Nat.mod_two_eq_zero_or_one x with q | q <;> rw [q] at h ⊢ <;> subst h <;> rfl

lemma bodd_mod' (h : x%2 = y%2) : x.bodd = y.bodd := by rw [par_two,par_two y,h]

lemma phs_of (h : ∀ s < t, (right^[s] x).bodd = (right^[s] y).bodd) : phs t x = phs t y :=
  itin t x y h

section
variable (G : Good Strong M) (A : ¬ Supply 3 3)
include G

lemma paired (v : V M u) (d : IsD u) (s : ℕ) :
    (right^[2*s+1] u).bodd = (right^[2*s] u).bodd := by
  rw [iterate_succ_apply']
  exact bodd_mod' ((v.iter G _).steps G (v.even G d s)).2.1

include A

lemma never (v : V M u) (u4 : 4 ≤ u) (s : ℕ) : ¬ Strong (right^[s] u) (right^[s] u+1) :=
  (v.iter G s).fail G A (Nat.lt_succ_self _) (Nat.le_succ _) (by omega)
    (u4.trans (right_ge u s))

/-- Two even ages of a chain with equal bits up to a first, late and even, difference. -/
theorem ages (v : V M c) (d : IsD c) (c5 : 5 ≤ c) (n : ℕ) : ∃ u w b, V M u ∧ IsD u ∧ 5 ≤ u ∧
    V M w ∧ IsD w ∧ 5 ≤ w ∧ n ≤ 2*b ∧
    (∀ s < 2*b, (right^[s] u).bodd = (right^[s] w).bodd) ∧
    (right^[2*b] u).bodd = false ∧ (right^[2*b] w).bodd = true := by
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => fun s : Fin n => (right^[s.val] (right^[2*i] c)).bodd)
  wlog ij : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  have dif : ∃ s, (right^[s] (right^[2*i] c)).bodd ≠ (right^[s] (right^[2*j] c)).bodd := by
    by_contra! g
    refine nonperiodic (x := right^[2*i] c) (q := 2*(j-i))
      (never G A (v.iter G _) (by have := right_ge c (2*i); omega)) (by omega) 0 fun t _ => ?_
    rw [iterate_add_apply,← iterate_add_apply right (2*(j-i)) (2*i),
      show 2*(j-i)+2*i = 2*j by omega]
    exact (g t).symm
  classical
  have fst := Nat.find_spec dif
  have mn : ∀ s < Nat.find dif, _ := fun s h => not_not.1 (Nat.find_min dif h)
  have ln : n ≤ Nat.find dif := by
    by_contra! l
    exact fst (congrFun e ⟨_,l⟩)
  generalize Nat.find dif = t at *
  have vi := v.iter G (2*i)
  have vj := v.iter G (2*j)
  have di := v.even G d i
  have dj := v.even G d j
  have gi := right_ge c (2*i)
  have gj := right_ge c (2*j)
  generalize right^[2*i] c = u at *
  generalize right^[2*j] c = w at *
  obtain ⟨b,rfl⟩ : ∃ b, t = 2*b := by
    rcases Nat.even_or_odd' t with ⟨b,q | q⟩
    · exact ⟨b,q⟩
    · subst q
      exact (fst (by rw [paired G vi di,paired G vj dj]; exact mn _ (by omega))).elim
  cases o : (right^[2*b] u).bodd
  · refine ⟨u,w,b,vi,di,by omega,vj,dj,by omega,ln,mn,o,?_⟩
    rw [o] at fst
    exact Bool.eq_true_of_not_eq_false fst.symm
  · refine ⟨w,u,b,vj,dj,by omega,vi,di,by omega,ln,fun s h => (mn s h).symm,?_,o⟩
    rw [o] at fst
    exact Bool.eq_false_of_not_eq_true fst.symm

omit A in
/-- A late match of the left cut with the other next letter. -/
lemma change_right (A : ¬ Supply 3 3) (v : V M u) (d : IsD u) (u5 : 5 ≤ u) (r : ℕ) :
    ∃ y ≥ 5, phs r y = phs r u ∧ k y = true := by
  obtain ⟨p,Y,h⟩ := must_change (never G A v (by omega) 0)
  have s : Strong u u := Strong.sub (v.sides G).1 (by omega) le_rfl le_rfl
  obtain ⟨y,l,a⟩ := Strong.far s le_rfl (r+p) (Y+5)
  refine ⟨y,by omega,truncBits (Nat.le_add_right _ _) a.bits,?_⟩
  have := h y (by omega) (truncBits (Nat.le_add_left _ _) a.bits)
  change k y ≠ k u at this
  rw [(letters_D d).1] at this
  exact Bool.eq_true_of_not_eq_false this

omit A in
/-- The mirror statement at the right cut. -/
lemma change_left (A : ¬ Supply 3 3) (v : V M u) (d : IsD u) (u5 : 5 ≤ u) (r : ℕ) :
    ∃ y ≥ 5, phs r y = phs r (u+4) ∧ k (y-1) = true := by
  have f : ¬ Strong (u+4-1) (u+4) := fun g => v.fail G A (show u < u+3 by omega) le_rfl
    (by omega) (by omega) (Strong.sub g (x := u+3) (y := u+3) (by omega) le_rfl (by omega))
  obtain ⟨p,Y,h⟩ := must_change' (by omega) f
  have s : Strong (u+4) (u+4) := Strong.sub (v.sides G).2 le_rfl le_rfl (by omega)
  obtain ⟨y,l,a⟩ := Strong.far s le_rfl (r+p) (Y+5)
  refine ⟨y,by omega,truncBits (Nat.le_add_right _ _) a.bits,?_⟩
  have := h y (by omega) (truncBits (Nat.le_add_left _ _) a.bits)
  change k (y-1) ≠ k (u+3) at this
  rw [(letters_D d).2.2.2] at this
  exact Bool.eq_true_of_not_eq_false this

omit G A in
lemma agree_left (a3 : 3 ≤ a) (c3 : 3 ≤ c) (h : phs j c = phs j a) (mj : m ≤ 2*j) (im : i < m) :
    k (right^[j] c-1-i) = k (right^[j] a-1-i) := by
  have g : At (0+j) a a c := by
    rw [Nat.zero_add]; exact ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],h⟩
  obtain ⟨p,e⟩ := pads_copy a3 le_rfl c3 j g
  rw [Nat.sub_self,Nat.add_zero] at e
  have o := own_margin a3 j
  have := p.letter (x := right^[j] a-1-i) (by omega) (by omega)
  rwa [show left^[j] c+(right^[j] a-1-i-left^[j] a) = right^[j] c-1-i by omega] at this

omit G A in
lemma agree_right (a3 : 3 ≤ a) (c3 : 3 ≤ c) (h : phs j c = phs j a) (mj : m ≤ 2*j) (im : i < m) :
    k (left^[j] c+i) = k (left^[j] a+i) := by
  have g : At (0+j) a a c := by
    rw [Nat.zero_add]; exact ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],h⟩
  obtain ⟨p,_⟩ := pads_copy a3 le_rfl c3 j g
  have o := own_margin a3 j
  have := p.letter (x := left^[j] a+i) (by omega) (by omega)
  rwa [Nat.add_sub_cancel_left] at this

/-- The three neighbourhoods with any margin. -/
theorem level (v : V M c) (d : IsD c) (c5 : 5 ≤ c) (m : ℕ) :
    ∃ x y x₁ y₁ x₂ y₂, Level m x y x₁ y₁ x₂ y₂ := by
  obtain ⟨u,w,b,vu,du,u5,vw,dw,w5,lb,eq,e0,e1⟩ := ages G A v d c5 (m+4)
  obtain ⟨a,rfl⟩ : ∃ a, b = a+1 := ⟨b-1,by omega⟩
  obtain ⟨y1,l1,h1,k1⟩ := change_right G A vu du u5 (2*(a+1)+1)
  obtain ⟨z1,l1',h1',k1'⟩ := change_right G A vw dw w5 (2*(a+1)+1)
  obtain ⟨y2,l2,h2,k2⟩ := change_left G A vu du u5 (2*(a+1)+1)
  obtain ⟨z2,l2',h2',k2'⟩ := change_left G A vw dw w5 (2*(a+1)+1)
  have bw : phs (2*(a+1)) w = phs (2*(a+1)) u := (phs_of eq).symm
  have aw := at_D du dw bw
  have bv : phs (2*(a+1)) (w+4) = phs (2*(a+1)) (u+4) := by
    have := (aw.sub (x := u+4) (z := u+4) (by omega) le_rfl le_rfl).bits
    rwa [Nat.add_sub_cancel_left] at this
  have fu := vu.foot G
  have fw := vw.foot G
  have even4 : ∀ n : ℕ, (n+4).bodd = n.bodd := fun n => bodd_mod' (by omega)
  -- parities of the changed cuts
  have r1 : ∀ s < 2*(a+1)+1, (right^[s] y1).bodd = (right^[s] u).bodd := fun s h =>
    itin_par (by omega) (by omega) h1 h
  have r2 : ∀ s < 2*(a+1)+1, (left^[s] y2).bodd = (right^[s] u).bodd := fun s h => by
    rw [itin_par' (by omega) (by omega) h2 h,fu,even4]
  have t1 := itin_par (by omega) (by omega) h1' (Nat.lt_succ_self (2*(a+1)))
  have t2 := itin_par' (by omega) (by omega) h2' (Nat.lt_succ_self (2*(a+1)))
  rw [fw,even4] at t2
  have b1 : phs (2*(a+1)) z1 = phs (2*(a+1)) y1 :=
    (truncBits (Nat.le_succ _) h1').trans (bw.trans (truncBits (Nat.le_succ _) h1).symm)
  have b2 : phs (2*(a+1)) z2 = phs (2*(a+1)) y2 :=
    (truncBits (Nat.le_succ _) h2').trans (bv.trans (truncBits (Nat.le_succ _) h2).symm)
  have odd : ∀ {p q : ℕ}, p.bodd = true → q.bodd = false → p%2 ≠ q%2 := fun hp hq => by
    rw [mod_bodd hp,mod_bodd hq]; decide
  have a1 : At (2*(a+1)) y1 (y1+1) z1 := ⟨by
    rw [Nat.add_sub_cancel_left,seg_single,seg_single,k1,k1'],b1⟩
  have a2 : At (2*(a+1)) (y2-1) y2 (z2-1) := by
    have g : At (2*(a+1)) y2 y2 z2 :=
      ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],b2⟩
    exact g.left (by omega) (by omega) le_rfl (by rw [k2,k2'])
  have dg := vu.even G du (a+1)
  have da := vu.even G du a
  refine ⟨right^[2*(a+1)+1] u,right^[2*(a+1)+1] w,right^[2*(a+1)+1] y1,right^[2*(a+1)+1] z1,
    left^[2*(a+1)+1] y2,left^[2*(a+1)+1] z2,?_,?_,?_,?_,?_,?_,?_⟩
  · have o := own_margin (show 3 ≤ u by omega) (2*(a+1)+1)
    have o' := own_margin (show 3 ≤ u+4 by omega) (2*(a+1)+1)
    rw [fu] at o'
    exact carry_right (by omega) (Nat.le_add_right _ _) (by omega) aw (odd e1 e0)
      (by omega) (by omega)
  · have o := own_margin (show 3 ≤ y1 by omega) (2*(a+1)+1)
    have o' := right_margin k1 (2*(a+1)+1) (by omega)
    exact carry_right (by omega) (Nat.le_add_right y1 1) (by omega) a1
      (odd (t1.trans e1) ((r1 _ (Nat.lt_succ_self _)).trans e0)) (by omega) (by omega)
  · have o := own_margin (show 3 ≤ y2 by omega) (2*(a+1)+1)
    have o' := left_margin (show 3 ≤ y2-1 by omega) k2 (2*(a+1)+1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at o'
    have e : z2-1+(y2-(y2-1)) = z2 := by omega
    have := carry_left (m := m) (by omega) (by omega) (by omega) a2
      (by rw [e]; exact odd (t2.trans e1) ((r2 _ (Nat.lt_succ_self _)).trans e0))
      (by omega) (by omega)
    rwa [e] at this
  · have g := ((vu.iter G (2*(a+1))).steps G dg).1
    rw [iterate_succ_apply']
    rcases g with ⟨_,g⟩ | ⟨g,_⟩
    · exact letters_X g
    · rw [mod_bodd e0] at g; exact absurd g (by decide)
  · exact fun i hi => agree_left (by omega) (by omega) h1 (by omega) hi
  · intro i hi
    have := agree_right (by omega) (by omega) h2 (show m ≤ 2*(2*(a+1)+1) by omega) hi
    rwa [fu] at this
  · have q1 : k (right^[2*a] y1) = true := by
      have := (letter_iff (x := y1) (y := u) (j := 2*a) fun i hi => r1 i (by omega)).not
      rw [(letters_D da).1,k1,(letters_D du).1] at this
      exact Bool.eq_true_of_not_eq_false (this.2 (by decide))
    have q2 : k (left^[2*a] y2-1) = true := by
      have := (letter_iff' (x := y2) (y := u+4) (j := 2*a) (by omega) (by omega) fun i hi =>
        itin_par' (by omega) (by omega) h2 (by omega)).not
      rw [fu,show right^[2*a] u+4-1 = right^[2*a] u+3 by omega,(letters_D da).2.2.2,k2,
        show u+4-1 = u+3 by omega,(letters_D du).2.2.2] at this
      exact Bool.eq_true_of_not_eq_false (this.2 (by decide))
    have pp := paired G vu du a
    have c1 := centre_right q1
      (by have := r1 (2*a+1) (by omega)
          rw [iterate_succ_apply'] at this
          rw [this,r1 (2*a) (by omega)]; exact pp)
      (by have := r1 (2*a+2) (by omega)
          rw [iterate_succ_apply',iterate_succ_apply'] at this
          rw [this]; exact e0)
    have c2 := centre_left (s := left^[2*a] y2)
      ((show 3 ≤ y2 by omega).trans (left_iter_ge (show 3 ≤ y2 by omega) (2*a) |>.trans' (by omega))) q2
      (by have := r2 (2*a+1) (by omega)
          rw [iterate_succ_apply'] at this
          rw [this,r2 (2*a) (by omega)]; exact pp)
      (by have := r2 (2*a+2) (by omega)
          rw [iterate_succ_apply',iterate_succ_apply'] at this
          rw [this]; exact e0)
    rw [r1 (2*a) (by omega)] at c1
    rw [r2 (2*a) (by omega)] at c2
    have s1 : right^[2*(a+1)+1] y1 = right (right (right (right^[2*a] y1))) := by
      rw [show 2*(a+1)+1 = 2*a+1+1+1 by omega,iterate_succ_apply',iterate_succ_apply',
        iterate_succ_apply']
    have s2 : left^[2*(a+1)+1] y2 = left (left (left (left^[2*a] y2))) := by
      rw [show 2*(a+1)+1 = 2*a+1+1+1 by omega,iterate_succ_apply',iterate_succ_apply',
        iterate_succ_apply']
    rw [s1,s2]
    cases f : (right^[2*a] u).bodd
    · exact .inl ⟨c1.1,c1.2.1,(c1.2.2.1 f).1,(c1.2.2.1 f).2,c2.2.2.1 f,c2.2.1,c2.1⟩
    · exact .inr ⟨c1.1,c1.2.1,c1.2.2.2 f,(c2.2.2.2 f).2,(c2.2.2.2 f).1,c2.2.1,c2.1⟩
end

#print axioms ages
#print axioms level
end Kol.Pairs.Orb
