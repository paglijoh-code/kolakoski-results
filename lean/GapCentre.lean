import GapValid

/-! gap-centres: a recurrent record without deep copies forces a parity pattern found only at the
middle of a gap 1221. -/
namespace Kol.Pairs
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c d e x y z r q n m N M B i j u v L T K s g : ℕ} {β : Bool}

/-- The word w starts after cut x and C(x) begins with m. -/
def Rec (w m : List Bool) (x : ℕ) := seg x (x+w.length) = w ∧ phs m.length x = m
def Recur (w m : List Bool) := ∀ N, ∃ x ≥ N, Rec w m x
/-- Arbitrarily late copies with D strongly supplied sites on both sides, jointly. -/
def Deep (w m : List Bool) := ∀ D N, ∃ x ≥ N, D ≤ x ∧ Rec w m x ∧
  Strong (x-D) (x+w.length+D)

/-- All late cuts with the bits of z are interior to gaps. -/
def Trap (M n z : ℕ) := ∃ Y, ∀ y ≥ Y, phs n y = phs n z → ∃ e, V M e ∧ Ins e y

lemma pigeon {α : Type*} {Φ : ℕ → Prop} (f : ℕ → α) (fin : (Set.range f).Finite)
    (h : ∀ Z, ∃ x ≥ Z, Φ x) : ∃ t, ∀ Z, ∃ x ≥ Z, Φ x ∧ f x = t := by
  classical
  by_contra! g
  choose Z hZ using g
  obtain ⟨x,l,p⟩ := h (fin.toFinset.sup Z)
  exact hZ (f x) x ((Finset.le_sup (fin.mem_toFinset.2 ⟨x,rfl⟩)).trans l) p rfl

lemma phs_range (n : ℕ) : (Set.range (phs n)).Finite := by
  refine (List.finite_length_eq Bool n).subset ?_
  rintro _ ⟨x,rfl⟩
  exact length_phs n x

/-- A step by P, or by ρ or λ according to a bit. -/
def side' (β : Bool) (y : ℕ) : ℕ := if β then right y else left y
def off (β : Bool) : ℕ := if β then 1 else 3

lemma bits_P (h : phs (n+1) y = phs (n+1) x) : phs n (P y) = phs n (P x) := by
  rw [phs_succ,phs_succ] at h
  exact (List.cons.inj h).2
lemma bits_side (hx : 3 ≤ x) (hy : 3 ≤ y) (h : phs (n+1) y = phs (n+1) x) :
    phs n (side' β y) = phs n (side' β x) := by
  cases β with
  | true => exact bits_right hx hy 1 h
  | false => exact bits_left hx hy 1 h
lemma side_ge (hy : 3 ≤ y) : y ≤ side' β y := by
  have := le_P y
  have := left_grows hy
  cases β with
  | true => show y ≤ P y+1; omega
  | false => show y ≤ left y; omega

section
variable (G : Good Strong M)
include G

/-- Two steps carry the centre of a gap 1221 to the centre of the next. -/
lemma centre_two (h : V M c) (d : IsD c) : P (c+2) = right c+2 ∧
    side' c.bodd (P (c+2)) = right^[2] c+2 := by
  have e : P (c+2) = right c+2 := by have := d.2.1; unfold right; omega
  refine ⟨e,?_⟩
  rw [e]
  show _ = right (right c)+2
  rcases (h.steps G d).1 with ⟨p,X⟩ | ⟨p,Y⟩
  · rw [show c.bodd = false by rw [par_two,p]; rfl]
    show left (right c+2) = _
    have := X.2.1
    have r : right (right c) = P (right c)+1 := rfl
    have l : left (right c+2) = P (right c+2)-1 := rfl
    omega
  · rw [show c.bodd = true by rw [par_two,p]; rfl]
    show right (right c+2) = _
    have := Y.2.1
    have r : right (right c) = P (right c)+1 := rfl
    have l : right (right c+2) = P (right c+2)+1 := rfl
    omega

variable (A : ¬ Supply 3 3)
include A

/-- Pulling a gap back through a P step and a side step. Either both gaps are 1221 and the cut is
the centre, or the first is not, and the side taken fixes the offsets. -/
theorem two_back (R : Rows Strong B) : ∃ Z, ∀ g y, ∀ β : Bool, Z ≤ g → V M g →
    Ins g (side' β (P y)) → ∃ e, V M e ∧ Ins e y ∧ right^[2] e = g ∧
      ((IsD e ∧ y = e+2) ∨
        (¬ IsD e ∧ P y = right e+off β ∧ side' β (P y) = g+off β)) := by
  obtain ⟨Z,hZ⟩ := V.pull G A R
  refine ⟨right Z,fun g y β l h i => ?_⟩
  obtain ⟨e1,v1,rfl,i1⟩ := hZ g _ (by have := le_P Z; unfold right at l; omega) h i (P y) (by
    cases β with
    | true => exact Or.inr (Or.inr rfl)
    | false => exact Or.inr (Or.inl rfl))
  have l1 : Z ≤ e1 := by
    by_contra! q
    have := P_strictMono q
    unfold right at l; omega
  obtain ⟨e,v,rfl,i0⟩ := hZ e1 _ l1 v1 i1 y (Or.inl rfl)
  refine ⟨e,v,i0,rfl,?_⟩
  have o : y = e+1 ∨ y = e+2 ∨ y = e+3 := by unfold Ins at i0; omega
  have r : right e = P e+1 := rfl
  by_cases d : IsD e
  · refine Or.inl ⟨d,?_⟩
    obtain ⟨d1,d2,d3,-⟩ := d
    unfold Ins at i1
    rcases o with rfl | rfl | rfl <;> omega
  · refine Or.inr ⟨d,?_⟩
    have o1 : P y = right e+1 ∨ P y = right e+3 := by
      unfold Ins at i1
      rcases v.cases G with d' | ⟨d1,d2,d3,-⟩ | ⟨d1,d2,d3,-⟩
      · exact (d d').elim
      · rcases o with rfl | rfl | rfl <;> omega
      · rcases o with rfl | rfl | rfl <;> omega
    obtain ⟨d1,-,d3,-⟩ := v.other G d
    have r1 : right (right e) = P (right e)+1 := rfl
    unfold Ins at i
    cases β with
    | true =>
      have s : ∀ t, side' true t = P t+1 := fun _ => rfl
      rw [s] at i ⊢
      show P y = right e+1 ∧ _ = _+1
      rcases o1 with q | q <;> rw [q] at i ⊢ <;> omega
    | false =>
      have s : ∀ t, side' false t = P t-1 := fun _ => rfl
      rw [s] at i ⊢
      show P y = right e+3 ∧ _ = _+3
      rcases o1 with q | q <;> rw [q] at i ⊢ <;> omega

/-- At opposite phases the sides chosen along the way all agree. -/
theorem alternatives (R : Rows Strong B) (q n : ℕ) : ∀ c, V M c → IsD c → 4 ≤ c →
    Trap M q (right^[2*(n+1)] c+2) →
    ∃ Y, ∀ y ≥ Y, phs (q+2*(n+1)) y = phs (q+2*(n+1)) (c+2) →
      (∃ e, V M e ∧ IsD e ∧ y = e+2) ∨
      ∃ e, ∃ β : Bool, V M e ∧ ¬ IsD e ∧ P y = right e+off β ∧
        ∀ i < n+1, (right^[2*i] c).bodd = β := by
  obtain ⟨Z,hZ⟩ := two_back G A R
  have carry : ∀ c y p, V M c → IsD c → 4 ≤ c → 4 ≤ y → phs (p+2) y = phs (p+2) (c+2) →
      y ≤ side' c.bodd (P y) ∧ phs p (side' c.bodd (P y)) = phs p (right^[2] c+2) := by
    intro c y p v d c4 y4 e
    have a := le_P y
    have b := le_P (c+2)
    rw [← (centre_two G v d).2]
    exact ⟨a.trans (side_ge (by omega)),
      bits_side (by omega) (by omega) (bits_P (n := p+1) e)⟩
  induction n with
  | zero =>
    rintro c v d c4 ⟨Y,hY⟩
    refine ⟨max (Y+4) (Z+4),fun y hy e => ?_⟩
    obtain ⟨l,b⟩ := carry c y q v d c4 (by omega) e
    obtain ⟨g,vg,i⟩ := hY _ (by omega) b
    obtain ⟨e0,v0,_,_,o⟩ := hZ g y c.bodd (by unfold Ins at i; omega) vg i
    rcases o with ⟨d0,q0⟩ | ⟨d0,q0,_⟩
    · exact Or.inl ⟨e0,v0,d0,q0⟩
    · refine Or.inr ⟨e0,c.bodd,v0,d0,q0,fun i hi => ?_⟩
      rw [show i = 0 by omega]; rfl
  | succ n ih =>
    intro c v d c4 t
    have v2 := v.iter G 2
    have d2 := (v.steps G d).2.2
    obtain ⟨Y,hY⟩ := ih (right^[2] c) v2 d2 (by have := right_far' c 2; omega) (by
      rw [← iterate_add_apply]; exact t)
    refine ⟨max (Y+4) (Z+4),fun y hy e => ?_⟩
    obtain ⟨l,b⟩ := carry c y (q+2*(n+1)) v d c4 (by omega) e
    rcases hY _ (by omega) b with ⟨g,vg,dg,p⟩ | ⟨g,β,vg,dg,p,all⟩
    · have i : Ins g (side' c.bodd (P y)) := by rw [p]; unfold Ins; omega
      obtain ⟨e0,v0,_,rg,o⟩ := hZ g y c.bodd (by omega) vg i
      rcases o with ⟨d0,q0⟩ | ⟨d0,_,q0⟩
      · exact Or.inl ⟨e0,v0,d0,q0⟩
      · exfalso
        rw [p] at q0
        revert q0
        cases c.bodd <;> simp [off]
    · have i : Ins g (side' c.bodd (P y)) := by
        have r : right g = P g+1 := rfl
        have x1 : P g+2 ≤ P (side' c.bodd (P y)) := by
          have : 1 ≤ off β := by cases β <;> decide
          omega
        have x2 : P (side' c.bodd (P y)) ≤ P g+4 := by
          have : off β ≤ 3 := by cases β <;> decide
          omega
        constructor
        · by_contra! w
          have := P_mono w; omega
        · by_contra! w
          have := P_mono w
          have : P (g+4) = P g+6 := by
            rcases vg.cases G with w | w | w <;> exact w.2.2.2
          omega
      obtain ⟨e0,v0,_,rg,o⟩ := hZ g y c.bodd (by unfold Ins at i; omega) vg i
      rcases o with ⟨d0,_⟩ | ⟨d0,q0,q1⟩
      · exact (dg (by rw [← rg]; exact (v0.steps G d0).2.2)).elim
      · have same : c.bodd = β := by
          rw [q1] at p
          have r : right g = P g+1 := rfl
          rcases vg.cases G with w | w | w
          · exact (dg w).elim
          · obtain ⟨w1,w2,w3,-⟩ := w
            revert p
            cases c.bodd <;> cases β <;> intro p
            · rfl
            · change P (g+3) = right g+1 at p; omega
            · change P (g+1) = right g+3 at p; omega
            · rfl
          · obtain ⟨w1,w2,w3,-⟩ := w
            revert p
            cases c.bodd <;> cases β <;> intro p
            · rfl
            · change P (g+3) = right g+1 at p; omega
            · change P (g+1) = right g+3 at p; omega
            · rfl
        refine Or.inr ⟨e0,β,v0,d0,by rw [← same]; exact q0,fun i hi => ?_⟩
        cases i with
        | zero => exact same
        | succ i =>
          have := all i (by omega)
          rwa [← iterate_add_apply] at this

/-- Late occurrences of a record without deep copies stay near gaps. -/
theorem near_gap (R : Rows Strong B) {w m : List Bool} (no : ¬ Deep w m) :
    ∃ D N, ∀ x ≥ N, Rec w m x → ∃ e, V M e ∧ e ≤ x+D ∧ x ≤ e+D := by
  unfold Deep at no
  push Not at no
  obtain ⟨D,N,h⟩ := no
  obtain ⟨Z1,h1⟩ := bad_inside A R G (w.length+2*D)
  obtain ⟨Z2,h2⟩ := V.at_fail G
  refine ⟨D+w.length+4,max N (Z1+Z2+D),fun x hx r => ?_⟩
  obtain ⟨y,l,u,f⟩ := h1 (x-D) (x+w.length+D) (by omega) (by omega) (by omega)
    (h x (by omega) (by omega) r)
  obtain ⟨e,v,i⟩ := h2 y (by omega) f
  unfold Ins at i
  exact ⟨e,v,by omega,by omega⟩

/-- From some fixed number of steps on, the centre of an ancestor carries enough bits to stay
interior to gaps. -/
theorem trapped (R : Rows Strong B) {w m : List Bool} (rec' : Recur w m) (no : ¬ Deep w m) :
    ∃ q, ∀ K, ∃ c ≥ K, V M c ∧ IsD c ∧ Trap M q (c+2) := by
  obtain ⟨D,N,h⟩ := near_gap G A R no
  let n := w.length+2*D+5
  obtain ⟨Zb,hb⟩ := V.back A R
  have fw : ∀ j c, V M c → left^[j] (c+4) = right^[j] c+4 := by
    intro j c v
    induction j with
    | zero => rfl
    | succ j ih => rw [iterate_succ_apply',iterate_succ_apply',ih]; exact (v.iter G j).edge G
  refine ⟨n+3+m.length,fun K => ?_⟩
  obtain ⟨Z,hZ⟩ := V.backs A R (n+2) (max (right K) (max Zb 10))
  obtain ⟨x,hx,rx⟩ := rec' (max N (Z+D))
  obtain ⟨g,vg,g1,g2⟩ := h x (by omega) rx
  obtain ⟨c1,l1,v1,e1⟩ := hZ g (by omega) vg
  -- an ancestor 1221 at n+2 or n+3 steps
  obtain ⟨j,c,jn,jn',ck,c4,v,d,e⟩ : ∃ j c, n+2 ≤ j ∧ j ≤ n+3 ∧ K ≤ c ∧ 4 ≤ c ∧ V M c ∧ IsD c ∧
      right^[j] c = g := by
    by_cases d : IsD c1
    · have := le_P K
      exact ⟨n+2,c1,le_rfl,by omega,by unfold right at l1; omega,by omega,v1,d,e1⟩
    · obtain ⟨c,v,rfl⟩ := hb c1 (by omega) v1
      have ck : K ≤ c := by
        by_contra! q
        have := P_strictMono q
        unfold right at l1; omega
      have c4 : 4 ≤ c := by
        by_contra! q
        have := P_mono (show c ≤ 3 by omega)
        have : P 3 = 5 := by decide
        unfold right at l1; omega
      refine ⟨n+3,c,by omega,le_rfl,ck,c4,v,?_,e1⟩
      by_contra q
      exact d (v.other G q)
  refine ⟨c,ck,v,d,?_⟩
  -- the pad of the centre contains the record with room to spare
  have room : left^[j] (c+2)+2*n ≤ g ∧ g+4+2*n ≤ right^[j] (c+2) := by
    obtain ⟨s,hs⟩ : ∃ s, j = s+2 := ⟨j-2,by omega⟩
    have sn : n ≤ s := by omega
    have two : left^[2] (c+2) ≤ right^[2] c ∧ left^[2] (c+4) ≤ right^[2] (c+2) := by
      have a := d.2.1
      have b := d.2.2.2
      have r : right c = P c+1 := rfl
      have L : left (c+2) = right c+1 := by unfold left; omega
      have L4 : left (c+4) = right c+4 := by unfold left; omega
      have R2 : right (c+2) = right c+3 := by unfold right; omega
      show left (left (c+2)) ≤ right (right c) ∧ left (left (c+4)) ≤ right (right (c+2))
      rw [L,L4,R2]
      have l1 : left (right c+1) = P (right c+1)-1 := rfl
      have l4 : left (right c+4) = P (right c+4)-1 := rfl
      have r0 : right (right c) = P (right c)+1 := rfl
      have r3 : right (right c+3) = P (right c+3)+1 := rfl
      have p1 := P_next (right c)
      have p4 : P (right c+4) ≤ P (right c+3)+2 := P_next (right c+3)
      omega
    have k3 := left3' (show 3 ≤ c+2 by omega) 2
    have k4 := left3' (show 3 ≤ c+4 by omega) 2
    have o1 := own_margin k3 s
    have o2 := own_margin k4 s
    have m1 := right_mono two.1 s
    have m2 := right_mono two.2 s
    rw [← iterate_add_apply] at o1 o2 m1 m2
    rw [← hs] at o1 o2 m1 m2
    have := fw j c v
    omega
  obtain ⟨Zj,hj⟩ := V.backs A R j 0
  refine ⟨N+Zj+D+4,fun y hy b => ?_⟩
  have at0 : At (m.length+j) (c+2) (c+2) y :=
    ⟨by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],truncBits (by omega) b⟩
  obtain ⟨p,pe⟩ := pads_copy (by omega) le_rfl (by omega) j at0
  rw [Nat.sub_self,Nat.add_zero] at pe
  have sub := p.sub (x := x) (z := x+w.length) (by omega) (Nat.le_add_right _ _) (by omega)
  have Y : y ≤ left^[j] y := (Nat.le_add_right _ _).trans (left_iter_ge (by omega) j)
  obtain ⟨g',vg',h1,h2⟩ := h (left^[j] y+(x-left^[j] (c+2))) (by omega) ⟨by
    have := sub.word
    rw [Nat.add_sub_cancel_left] at this
    rw [this]; exact rx.1,sub.bits.trans rx.2⟩
  obtain ⟨c',_,v',e'⟩ := hj g' (by omega) vg'
  refine ⟨c',v',?_,?_⟩
  · by_contra! q
    have := right_mono q j
    omega
  · by_contra! q
    have a := fw j c' v'
    have b : left^[j] (c'+4) ≤ left^[j] y := by
      rcases q.eq_or_lt with q | q
      · rw [q]
      · exact (left_iter_mono (by omega) q j).le
    omega

end

#print axioms two_back
#print axioms alternatives
#print axioms near_gap
#print axioms trapped
end Kol.Pairs
