import AgeOrbit

/-! Two ordered sequences of cuts for the exact-return theorem. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

theorem room (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ y z, a < y ∧ y+6 ≤ z ∧ z+6 ≤ left y ∧ Tie a y ∧ Tie a z := by
  obtain ⟨i,hi,y,z,p,q,gap⟩ := twin s ax tie
  have ha : 3 ≤ a := by omega
  obtain ⟨n,hn,u,r⟩ := late ha hi (show HasAge a 0 i from ⟨_,p⟩) (3*(z+7))
  have l := plus ha (by omega) r p
  have b := plus ha (by omega) r q
  have h := LL ha (i+n)
  have m := l.lo
  have k := expand (Nat.zero_le (y+delta a u i))
  refine ⟨_,_,?_,?_,?_,l.bits,b.bits⟩
  · omega
  · omega
  · unfold left; omega

lemma apartSix (h : y+6 ≤ z) (i : ℕ) : R y 0 i+6 ≤ L z i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Rs,Ls]
    have := expand (show R y 0 i ≤ L z i by omega)
    unfold left right; omega

lemma fit (hy : 3 ≤ y) (yz : y+6 ≤ z) (zy : z+6 ≤ left y) (yx : y ≤ x) :
    ∃ j t, (t = y ∨ t = z) ∧ x ≤ L t j ∧ R t 0 j ≤ P x := by
  obtain ⟨i,l,r⟩ := bracket hy yx
  have sep : R z 0 i+6 ≤ L y (i+1) := apartSix zy i
  by_cases h : x ≤ L z i
  · have u := P_mono l
    rw [Ls] at sep
    unfold left at sep
    exact ⟨i,z,Or.inr rfl,h,by omega⟩
  · have u := P_mono (show L z i ≤ x by omega)
    have q := apartSix yz (i+1)
    rw [Ls] at q
    unfold left at q
    exact ⟨i+1,y,Or.inl rfl,r.le,by omega⟩

lemma within (ha : 3 ≤ a) (ay : a < y) (q : Tie a y) (j : ℕ) :
    ∃ d, Whole (L a j) (R a 0 j) d ∧ L a j+d = L y j ∧ R a 0 j+d = R y 0 j := by
  have w : Whole a a (y-a) := by
    intro n
    refine ⟨by omega,by simp [seg_self],?_⟩
    rw [Nat.add_sub_of_le ay.le,q n]
  obtain ⟨d,t,h,l⟩ := liftWhole ha le_rfl w j
  specialize l a le_rfl le_rfl
  rw [Nat.add_sub_of_le ay.le] at h l
  exact ⟨d,t,l,h⟩

def InStrip (a i x d : ℕ) :=
    Whole (L a i) (R a 0 i) d ∧ x ≤ L a i+d ∧ R a 0 i+d ≤ P x

lemma inside (ha : 3 ≤ a) (hh : 0 < h) (p : Place a 0 h y)
    (t : InStrip a (i+h) x d) : InStrip a i x (delta a y i+d) := by
  have q := moves ha hh p i
  obtain ⟨s,l,r⟩ := t
  have lo := q.lo
  have hi := q.hi
  refine ⟨?_,by omega,by omega⟩
  intro n
  have v := q.all n
  have w := (s n).inner lo (Nat.add_le_add_right (LR a 0 i) _) hi
  have pos := v.pos
  exact ⟨by omega,by rw [v.eq,w.eq,Nat.add_assoc,Nat.add_assoc],
    by rw [v.bits,w.bits,Nat.add_assoc]⟩

theorem window (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ D, ∀ n ≥ D, ∀ b ≥ Kol.u n, ∃ d, InStrip a (n-D) b d := by
  obtain ⟨y,z,h,l,r,ty,tz⟩ := room s ax tie
  obtain ⟨N,t⟩ := occupied s ax tie
  have ha : 3 ≤ a := by omega
  have mono : StrictMono Kol.u := strictMono_nat_of_lt_succ u_lt_succ
  have zu : z ≤ Kol.u z := mono.id_le _
  refine ⟨N+z+1,?_⟩
  intro n hn b hb
  have hzn := mono.monotone (show z ≤ n by omega)
  obtain ⟨j,w,p,q,f⟩ := fit (by omega) l r (by omega : y ≤ b)
  have wz : w ≤ Kol.u z := by rcases p with rfl|rfl <;> omega
  have bound := (center w 0 j).1.trans (P_iter_mono j wz)
  rw [u_add] at bound
  have nj := mono.le_iff_le.mp (hb.trans (q.trans bound))
  obtain ⟨v,m⟩ := t (j-(n-(N+z+1))) (by omega)
  have aw : a < w := by rcases p with rfl|rfl <;> omega
  have tw : Tie a w := by rcases p with rfl|rfl <;> assumption
  obtain ⟨d,c,ll,rr⟩ := within ha aw tw j
  have strip : InStrip a j b d := ⟨c,by omega,by omega⟩
  exact ⟨_,inside ha (by omega) m (by rwa [Nat.add_sub_of_le (by omega)])⟩

theorem twoInStrip (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) (i j : ℕ) :
    ∃ B, ∀ b ≥ B, ∃ d e, InStrip a i b d ∧ InStrip a j b e := by
  obtain ⟨D,h⟩ := window s ax tie
  obtain ⟨N,t⟩ := occupied s ax tie
  let n := D+N+i+j+1
  refine ⟨Kol.u n,?_⟩
  intro b hb
  obtain ⟨d,z⟩ := h n (by unfold n; omega) b hb
  have aux (k : ℕ) (l : k ≤ i+j) : ∃ e, InStrip a k b e := by
    obtain ⟨v,w⟩ := t (n-D-k) (by unfold n; omega)
    exact ⟨_,inside (by omega) (by unfold n; omega) w
      (by rwa [Nat.add_sub_of_le (by unfold n; omega)])⟩
  obtain ⟨e,r⟩ := aux i (by omega)
  obtain ⟨f,u⟩ := aux j (by omega)
  exact ⟨e,f,r,u⟩

#print axioms window
#print axioms twoInStrip
end Kol.Ages
