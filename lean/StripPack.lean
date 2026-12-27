import AgeWindows

/-! Separated whole marked copies. A pack has an ordered translation
for each index below its size, including for the empty seed. -/
namespace Kol.Strips
open Kol.Ages Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z h g u v k t : ℕ}

def Box (a b x y d : ℕ) := Whole a b d ∧ x ≤ a+d ∧ b+d ≤ y

lemma compose (ab : a ≤ b) (p : Box a b u v d) (q : Box u v x y e) :
    Box a b x y (d+e) := by
  obtain ⟨r,l,h⟩ := p
  obtain ⟨s,i,j⟩ := q
  refine ⟨?_,by omega,by omega⟩
  intro n
  have t := (s n).inner l (by omega : a+d ≤ b+d) h
  have pos := (r n).pos
  exact ⟨by omega,by rw [(r n).eq,t.eq,Nat.add_assoc,Nat.add_assoc],
    by rw [(r n).bits,t.bits,Nat.add_assoc]⟩

def Pack (a i x N : ℕ) := ∃ f : ℕ → ℕ,
    (∀ k < N, InStrip a i x (f k)) ∧
    ∀ k j, k < j → j < N → R a 0 i+f k+6 ≤ L a i+f j

def Fork (a m : ℕ) := ∀ i, ∃ u v,
    Box (L a i) (R a 0 i) (L a (i+m)) (R a 0 (i+m)) u ∧
    Box (L a i) (R a 0 i) (L a (i+m)) (R a 0 (i+m)) v ∧
    R a 0 i+u+6 ≤ L a i+v

theorem fork (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ m > 0, Fork a m := by
  obtain ⟨m,hm,y,z,p,q,sep⟩ := twin s ax tie
  have ha : 3 ≤ a := by omega
  have l := (LL ha m).trans p.lo
  refine ⟨m,hm,?_⟩
  intro i
  obtain ⟨u,w,ul,r⟩ := within ha (show a < y by omega) p.bits i
  obtain ⟨v,t,b,r'⟩ := within ha (show a < z by omega) q.bits i
  have j (c : ℕ) (h : Place a 0 m c) : L a (i+m) ≤ L c i ∧ R c 0 i ≤ R a 0 (i+m) := by
    unfold L R
    rw [Function.iterate_add_apply,Function.iterate_add_apply]
    exact ⟨lm.iterate i h.lo,rm.iterate i h.hi⟩
  have bz := j z q
  have by' := j y p
  have apart := apartSix (show y+6 ≤ z by omega) i
  exact ⟨u,v,⟨w,by omega,by omega⟩,⟨t,by omega,by omega⟩,by omega⟩

lemma double (p : Fork a m) (q : Pack a (i+m) x n) : Pack a i x (n*2) := by
  obtain ⟨u,v,r,s,gap⟩ := p i
  obtain ⟨f,h,sep⟩ := q
  let c (k : ℕ) := if k%2 = 0 then u else v
  have B (k : ℕ) : Box (L a i) (R a 0 i) (L a (i+m)) (R a 0 (i+m)) (c k) := by
    unfold c; split <;> assumption
  refine ⟨fun k => c k + f (k/2),fun k hk =>
    compose (LR a 0 i) (B k) (h (k/2) (by omega)),?_⟩
  intro k j kj jn
  change R a 0 i + (c k + f (k/2)) + 6 ≤ L a i + (c j + f (j/2))
  by_cases eq : k/2 = j/2
  · have ke : c k = u := ite_eq_left (by omega)
    have je : c j = v := ite_eq_right (by omega)
    rw [ke,je,eq]; omega
  · have s1 := sep (k/2) (j/2) (by omega) (by omega)
    have b1 := (B k).2.2
    have b2 := (B j).2.1
    omega

theorem many (p : Fork a m) (b : ℕ) (q : InStrip a (i+b*m) x d) :
    Pack a i x (2^b) := by
  induction b generalizing i with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero] at q
    exact ⟨fun _ => d,fun _ _ => q,fun k j h l => by simp at l; omega⟩
  | succ b ih =>
    rw [pow_succ]
    apply double p
    rw [Nat.succ_mul,show i+(b*m+m) = i+m+b*m by omega] at q
    exact ih q

#print axioms many
#print axioms fork
end Kol.Strips
