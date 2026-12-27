import AgeAdd

namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

lemma multiples (ha : 3 ≤ a) (p : HasAge a d i) (n : ℕ) : HasAge a d (n*i) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact ⟨_,base _ _⟩
  | succ n ih => rw [Nat.succ_mul]; exact additive ha ih p

lemma late (ha : 3 ≤ a) (pos : 0 < i) (p : HasAge a d i) (N : ℕ) :
    ∃ k ≥ N, HasAge a d k :=
  ⟨N*i,Nat.le_mul_of_pos_right _ pos,multiples ha p N⟩

lemma increase (ax : a+3 ≤ x) (i : ℕ) : delta a x i < delta a x (i+1) := by
  have aux (k : ℕ) : 3 ≤ delta a x k ∧ delta a x k < delta a x (k+1) := by
    induction k with
    | zero =>
      have := expand (show a ≤ x by omega)
      change 3 ≤ x-a ∧ x-a < P x-P a
      omega
    | succ k ih =>
      have t := expand (P_iter_mono (k+1) (show a ≤ x by omega))
      refine ⟨by omega,?_⟩
      have l : 3 ≤ delta a x (k+1) := by omega
      unfold delta at l ⊢
      rw [Function.iterate_succ_apply' P (k+1),Function.iterate_succ_apply' P (k+1)]
      omega
  exact (aux i).2

/-- No shared placement in consecutive bands. Translate the shared cut in
both orders, using a sufficiently late placement as the other summand. -/
theorem disjoint (ha : 3 ≤ a) (unique : Unique a d)
    (p : Place a d n y) (q : Place a d (n+1) y) : False := by
  obtain ⟨k,hk,x,r⟩ := late ha (Nat.succ_pos n) (show HasAge a d (n+1) from ⟨y,q⟩) 3
  have ax : a+3 ≤ x := by have := LL ha k; have := r.lo; omega
  have l := plus ha (by omega) r p
  have u := plus ha (by omega) r q
  have z : y+delta a x n = x+delta a y k := by
    by_cases hn : 0 < n
    · rw [Nat.add_comm n k] at l
      exact unique l (plus ha hn p r)
    · have ay : y = a := unique (by simpa [show n = 0 by omega] using p : Place a d 0 y) (base a d)
      rw [show n = 0 by omega,ay]
      simp [delta,Nat.add_sub_of_le (show a ≤ x by omega)]
  rw [Nat.add_comm (n+1) k] at u
  have w := unique u (plus ha (Nat.succ_pos n) q r)
  have := increase ax n
  omega

lemma Rmono (a d : ℕ) : Monotone (R a d) := rightMono (a+d)
lemma Lmono (ha : 3 ≤ a) : Monotone (L a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Ls]
  have := LL ha n
  exact (Nat.le_succ _).trans (left_grows (by omega))

theorem margins (ha : 3 ≤ a) (unique : Unique a d) (gr : Growing a d) (w : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ y, Place a d n y → L a n+w ≤ y ∧ y+w ≤ R a d n := by
  obtain ⟨N,t⟩ := gr (w+d)
  refine ⟨N+1,?_⟩
  rintro (_|n) hn y p
  · omega
  have l := p.lo
  have r := p.hi
  have s := t n (by omega)
  have u := t (n+1) (by omega)
  constructor
  · by_contra! h
    exact disjoint ha unique ⟨(Lmono ha (Nat.le_succ n)).trans l,by omega,p.word,p.bits⟩ p
  · by_contra! h
    exact disjoint ha unique p ⟨by omega,r.trans (Rmono a d (Nat.le_succ _)),p.word,p.bits⟩

theorem offset (ha : 3 ≤ a) (unique : Unique a d)
    (hn : 0 < n) (hi : 0 < i)
    (p : Place a d i x) (q : Place a d (i+g) y)
    (s : Place a d n u) (t : Place a d (n+g) v) :
    P^[g] u + y = P^[g] x + v := by
  have l := plus ha hn s p
  have r := plus ha hi p s
  rw [Nat.add_comm i n] at l
  have z := unique l r
  have l' := plus ha hn s q
  have r' := plus ha hi p t
  rw [show i+g+n = n+g+i by omega] at l'
  have z' := unique l' r'
  have e := congrArg (P^[g]) z
  rw [point ha hn s p.lo (by have := p.hi; omega),
    point ha hi p s.lo (by have := s.hi; omega)] at e
  omega

#print axioms disjoint
#print axioms margins
#print axioms offset
end Kol.Ages
