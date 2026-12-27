import SimEnds
import KolakoskiCore.Parity

/-! gap-orbits: aligned copies are exchanged after one step of opposite parity. -/
namespace Kol.Pairs.Orb
open List Function
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR
variable {a b c x y z r q n m N M B i j t s A C D T T' X : ℕ}

/-- The m letters on each side of the two cuts are exchanged. -/
def Opp (m x y : ℕ) := m ≤ x ∧ m ≤ y ∧ ∀ i < 2*m, k (y-m+i) = !k (x-m+i)

lemma letter_comp (h : seg c (c+n) = comp (seg a (a+n))) (hj : j < n) : k (c+j) = !k (a+j) := by
  rw [SQ.seg_eq_map,SQ.seg_eq_map] at h
  have := congrArg (fun l => l[j]?) h
  simpa [comp,List.getElem?_range hj] using this

lemma At.sum (h : At r a b c) (lo : a ≤ x) (hi : x ≤ b) : P (c+(x-a)) = P c+(P x-P a) := by
  have := (h.sub (x := a) (z := x) le_rfl lo hi).valsum lo
  rw [Nat.sub_self,Nat.add_zero] at this
  have := P_mono lo
  omega

lemma flip (h : At 0 A B C) (A1 : 1 ≤ A) (AB : A ≤ B) (C1 : 1 ≤ C) (ne : C.bodd = !A.bodd)
    (hi : i < right B-left A) : k (left C+i) = !k (left A+i) := by
  have s := At.sum h AB le_rfl
  have mo := P_mono AB
  have pa := le_P A
  have pc := le_P C
  have e2 := E_seg (show C ≤ C+(B-A) by omega)
  rw [h.word,ne,E_not,E_seg AB,s] at e2
  have e2 : seg (P C) (P C+(P B-P A)) = comp (seg (P A) (P A+(P B-P A))) := by
    rw [show P A+(P B-P A) = P B by omega]; exact e2.symm
  unfold right left at *
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · rw [Nat.add_zero,Nat.add_zero,SQ.k_pred_P C1,SQ.k_pred_P A1,ne]
  · rcases Nat.lt_or_ge (i-1) (P B-P A) with l | l
    · have := letter_comp e2 l
      rwa [show P C+(i-1) = P C-1+i by omega,show P A+(i-1) = P A-1+i by omega] at this
    · rw [show P C-1+i = P (C+(B-A)) by omega,show P A-1+i = P B by omega,k_P,k_P,
        par_two,par_two B]
      rw [par_two,par_two A] at ne
      have : C%2 ≠ A%2 := by intro q; rw [q] at ne; cases decide (A%2 = 1) <;> simp at ne
      rcases Nat.mod_two_eq_zero_or_one B with q | q
      · rw [q,show (C+(B-A))%2 = 1 by omega]; rfl
      · rw [q,show (C+(B-A))%2 = 0 by omega]; rfl

lemma flip_at (h : At 0 A B C) (A1 : 1 ≤ A) (AB : A ≤ B) (C1 : 1 ≤ C) (ne : C.bodd = !A.bodd)
    (o : T+P C = T'+P A) (m1 : left A+m ≤ T) (m2 : T+m ≤ right B) : Opp m T T' := by
  have pa := le_P A
  have pc := le_P C
  have a0 : left A = P A-1 := rfl
  have c0 : left C = P C-1 := rfl
  refine ⟨by omega,by omega,fun i hi => ?_⟩
  have := flip h A1 AB C1 ne (i := T-m+i-left A) (by omega)
  rwa [show left C+(T-m+i-left A) = T'-m+i by omega,
    show left A+(T-m+i-left A) = T-m+i by omega] at this

lemma bodd_ne (h : (C+(X-A))%2 ≠ X%2) (l : A ≤ X) : C.bodd = !A.bodd := by
  rw [par_two,par_two A]
  rcases Nat.mod_two_eq_zero_or_one A with q | q
  · rw [q,show C%2 = 1 by omega]; rfl
  · rw [q,show C%2 = 0 by omega]; rfl

/-- The iterated pads of a copy, with both carried ends. -/
lemma track (a3 : 3 ≤ a) (ab : a ≤ b) (c3 : 3 ≤ c) (h : At t a b c) :
    At 0 (left^[t] a) (right^[t] b) (left^[t] c) ∧
    right^[t] c = left^[t] c+(right^[t] a-left^[t] a) ∧
    left^[t] (c+(b-a)) = left^[t] c+(left^[t] b-left^[t] a) := by
  have h' : At (0+t) a b c := by rwa [Nat.zero_add]
  have p := pads_copy a3 ab c3 t h'
  have h0 := h'.sub (x := a) (z := a) le_rfl le_rfl ab
  rw [Nat.sub_self,Nat.add_zero] at h0
  have q := (pads_copy (r := 0) a3 le_rfl c3 t h0).2
  have s := (pads_copy (a3.trans ab) le_rfl (show 3 ≤ c+(b-a) by omega) t
    (h'.sub (x := b) (z := b) ab le_rfl le_rfl)).2
  rw [Nat.sub_self,Nat.add_zero] at q s
  have m1 := pads_le (le_refl b) t
  have m2 := left_monotone t ab
  have p2 := p.2
  exact ⟨p.1,q,by omega⟩

/-- The start of a copy, carried t+1 steps, separates exchanged neighbourhoods. -/
lemma carry_right (a3 : 3 ≤ a) (ab : a ≤ b) (c3 : 3 ≤ c) (h : At t a b c)
    (ne : (right^[t] c)%2 ≠ (right^[t] a)%2) (m1 : left^[t+1] a+m ≤ right^[t+1] a)
    (m2 : right^[t+1] a+m ≤ right^[t+1] b) : Opp m (right^[t+1] a) (right^[t+1] c) := by
  obtain ⟨p,q,_⟩ := track a3 ab c3 h
  have l1 := pads_le (le_refl a) t
  have l2 := (right_mono ab t)
  have u := At.sum p l1 l2
  rw [← q] at u
  have g1 := left_iter_ge a3 t
  have g2 := left_iter_ge c3 t
  rw [iterate_succ_apply'] at m1 m2 ⊢
  rw [iterate_succ_apply'] at m1 m2 ⊢
  have mo := P_mono l1
  exact flip_at p (by omega) (l1.trans l2) (by omega) (bodd_ne (by rwa [← q]) l1)
    (by
      change P (right^[t] a)+1+P (left^[t] c) = P (right^[t] c)+1+P (left^[t] a)
      omega) m1 m2

/-- The same for the end of a copy. -/
lemma carry_left (a3 : 3 ≤ a) (ab : a ≤ b) (c3 : 3 ≤ c) (h : At t a b c)
    (ne : (left^[t] (c+(b-a)))%2 ≠ (left^[t] b)%2) (m1 : left^[t+1] a+m ≤ left^[t+1] b)
    (m2 : left^[t+1] b+m ≤ right^[t+1] b) : Opp m (left^[t+1] b) (left^[t+1] (c+(b-a))) := by
  obtain ⟨p,_,q⟩ := track a3 ab c3 h
  have l1 := left_monotone t ab
  have l2 := pads_le (le_refl b) t
  have u := At.sum p l1 l2
  rw [← q] at u
  have g1 := left_iter_ge a3 t
  have g2 := left_iter_ge c3 t
  have mo := P_mono l1
  have e1 := le_P (left^[t] a)
  have e2 := le_P (left^[t] c)
  have o : P (left^[t] b)-1+P (left^[t] c) = P (left^[t] (c+(b-a)))-1+P (left^[t] a) := by omega
  have r1 : left^[t+1] b = left (left^[t] b) := iterate_succ_apply' _ _ _
  have r2 : left^[t+1] (c+(b-a)) = left (left^[t] (c+(b-a))) := iterate_succ_apply' _ _ _
  have r3 : right^[t+1] b = right (right^[t] b) := iterate_succ_apply' _ _ _
  have r4 : left^[t+1] a = left (left^[t] a) := iterate_succ_apply' _ _ _
  rw [r1,r4] at m1
  rw [r1,r3] at m2
  rw [r1,r2]
  exact flip_at p (by omega) (l1.trans l2) (by omega) (bodd_ne (by rwa [← q]) l1) o m1 m2

/-! The letters next to a carried cut. -/

lemma right_two (h : k x = true) : k (right x) = x.bodd ∧ k (right x+1) = !x.bodd ∧
    (k (x+1) = true → k (right x+2) = !x.bodd ∧ k (right x+3) = x.bodd) ∧
    (k (x+1) = false → k (right x+2) = x.bodd) := by
  have s := sum_two h
  have e : k (P (x+1)) = !x.bodd := by rw [k_P,Nat.bodd_succ]
  have f : k (P (x+2)) = x.bodd := by rw [k_P,Nat.bodd_succ,Nat.bodd_succ,Bool.not_not]
  refine ⟨k_P_succ h,by rw [← e,s]; rfl,fun g => ?_,fun g => ?_⟩
  · have s' : P (x+2) = P (x+1)+2 := sum_two g
    have e' := k_P_succ g
    rw [Nat.bodd_succ] at e'
    exact ⟨by rw [← e',s]; rfl,by rw [← f,s',s]; rfl⟩
  · have s' : P (x+2) = P (x+1)+1 := sum_one g
    rw [← f,s',s]; rfl

lemma right_one (h : k x = false) : k (right x) = !x.bodd ∧
    (k (x+1) = true → k (right x+1) = !x.bodd) := by
  have s := sum_one h
  have e : k (P (x+1)) = !x.bodd := by rw [k_P,Nat.bodd_succ]
  refine ⟨by rw [← e,s]; rfl,fun g => ?_⟩
  have e' := k_P_succ g
  rw [Nat.bodd_succ] at e'
  rw [← e',s]; rfl

lemma left_two (y1 : 1 ≤ y) (h : k (y+1) = true) : k (left (y+2)-1) = !y.bodd ∧
    k (left (y+2)-2) = y.bodd ∧
    (k y = true → k (left (y+2)-3) = y.bodd ∧ k (left (y+2)-4) = !y.bodd) ∧
    (k y = false → k (left (y+2)-3) = !y.bodd) := by
  have s : P (y+2) = P (y+1)+2 := sum_two h
  have l := le_P y
  have g0 := sum_ge y
  have e : k (P (y+1)) = !y.bodd := by rw [k_P,Nat.bodd_succ]
  have f : k (P (y+1)-1) = y.bodd := by rw [SQ.k_pred_P (by omega),Nat.bodd_succ,Bool.not_not]
  have w : left (y+2) = P (y+1)+1 := by unfold left; omega
  rw [w]
  refine ⟨e,by rw [← f]; congr 1,fun g => ?_,fun g => ?_⟩
  · have s' := sum_two g
    rw [show P (y+1)+1-3 = P y by omega,show P (y+1)+1-4 = P y-1 by omega]
    exact ⟨k_P y,SQ.k_pred_P y1⟩
  · have s' := sum_one g
    rw [show P (y+1)+1-3 = P y-1 by omega]
    exact SQ.k_pred_P y1

lemma left_one (h : k (y+1) = false) : k (left (y+2)-1) = y.bodd ∧
    (k y = true → k (left (y+2)-2) = y.bodd) := by
  have s : P (y+2) = P (y+1)+1 := sum_one h
  have f : k (P (y+1)-1) = y.bodd := by rw [SQ.k_pred_P (by omega),Nat.bodd_succ,Bool.not_not]
  have w : left (y+2) = P (y+1) := by unfold left; omega
  rw [w]
  refine ⟨f,fun g => ?_⟩
  have s' := sum_two g
  rw [show P (y+1)-2 = P y by omega]
  exact k_P y

/-- Three steps on the right of a cut before a 2, with paired parities, the last one even. -/
lemma centre_right (h : k s = true) (p1 : (right s).bodd = s.bodd)
    (p2 : (right (right s)).bodd = false) :
    k (right (right (right s))) = false ∧ k (right (right (right s))+1) = true ∧
    (s.bodd = false → k (right (right (right s))+2) = true ∧ k (right (right (right s))+3) = false) ∧
    (s.bodd = true → k (right (right (right s))+2) = false) := by
  obtain ⟨a1,a2,_,_⟩ := right_two h
  generalize right s = u at *
  cases o : s.bodd <;> rw [o] at p1 a1 a2
  · obtain ⟨b1,b2⟩ := right_one a1
    have b2 := b2 a2
    generalize right u = v at *
    rw [p1] at b1 b2
    obtain ⟨c1,c2,c3,_⟩ := right_two b1
    have c3 := c3 b2
    rw [p2] at c1 c2 c3
    exact ⟨c1,c2,fun _ => c3,fun g => absurd g (by decide)⟩
  · obtain ⟨b1,b2,_,_⟩ := right_two a1
    generalize right u = v at *
    rw [p1] at b1 b2
    obtain ⟨c1,c2,_,c3⟩ := right_two b1
    have c3 := c3 b2
    rw [p2] at c1 c2 c3
    exact ⟨c1,c2,fun g => absurd g (by decide),fun _ => c3⟩

/-- The mirror statement. -/
lemma centre_left (s3 : 3 ≤ s) (h : k (s-1) = true) (p1 : (left s).bodd = s.bodd)
    (p2 : (left (left s)).bodd = false) :
    k (left (left (left s))-1) = true ∧ k (left (left (left s))-2) = false ∧
    (s.bodd = false → k (left (left (left s))-3) = true) ∧
    (s.bodd = true → k (left (left (left s))-3) = false ∧ k (left (left (left s))-4) = true) := by
  have g1 := left_grows s3
  have g2 := left_grows (show 3 ≤ left s by omega)
  obtain ⟨y,rfl⟩ : ∃ y, s = y+2 := ⟨s-2,by omega⟩
  have ev : ∀ n : ℕ, (n+2).bodd = n.bodd := fun n => by
    rw [Nat.bodd_succ,Nat.bodd_succ,Bool.not_not]
  obtain ⟨a1,a2,_,_⟩ := left_two (by omega) h
  generalize left (y+2) = u at *
  obtain ⟨u,rfl⟩ : ∃ y, u = y+2 := ⟨u-2,by omega⟩
  have a1 : k (u+1) = !y.bodd := a1
  have a2 : k u = y.bodd := a2
  rw [ev,ev] at p1
  rw [ev]
  cases o : y.bodd <;> rw [o] at p1 a1 a2
  · obtain ⟨b1,b2,_,_⟩ := left_two (by omega) a1
    generalize left (u+2) = v at *
    obtain ⟨v,rfl⟩ : ∃ y, v = y+2 := ⟨v-2,by omega⟩
    have b1 : k (v+1) = !u.bodd := b1
    have b2 : k v = u.bodd := b2
    rw [p1] at b1 b2
    obtain ⟨c1,c2,_,c3⟩ := left_two (by omega) b1
    have c3 := c3 b2
    rw [ev] at p2
    rw [p2] at c1 c2 c3
    exact ⟨c1,c2,fun _ => c3,fun g => absurd g (by decide)⟩
  · obtain ⟨b1,b2⟩ := left_one a1
    have b2 := b2 a2
    generalize left (u+2) = v at *
    obtain ⟨v,rfl⟩ : ∃ y, v = y+2 := ⟨v-2,by omega⟩
    have b1 : k (v+1) = u.bodd := b1
    have b2 : k v = u.bodd := b2
    rw [p1] at b1 b2
    obtain ⟨c1,c2,c3,_⟩ := left_two (by omega) b1
    have c3 := c3 b2
    rw [ev] at p2
    rw [p2] at c1 c2 c3
    exact ⟨c1,c2,fun g => absurd g (by decide),fun _ => c3⟩

#print axioms carry_right
#print axioms carry_left
#print axioms centre_right
#print axioms centre_left
end Kol.Pairs.Orb
