import PairBase

/-! limit-laws (1.4): six complete runs contain at least four ninths of each letter. -/
namespace Kol.Pairs
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.RO Kol.FC
variable {p q y n : ℕ}

/-- The letter sum of a complete run. -/
lemma run_sum (y : ℕ) : P (P (y+1)) = P (P y)+val (k y)*val y.bodd := by
  have h := SQ.run_len y
  rw [k_P] at h
  rw [P_succ y]
  cases e : k y
  · simp only [val,Bool.false_eq_true,ite_false,one_mul]
    rw [P_succ,k_P]; rfl
  · rw [e] at h
    have := h.mp rfl
    show P (P y+1+1) = _
    rw [P_succ,P_succ,k_P,this]
    cases y.bodd <;> simp [val]

lemma no_12121 (y : ℕ) : ¬ (k y = false ∧ k (y+1) = true ∧ k (y+2) = false ∧
    k (y+3) = true ∧ k (y+4) = false) := by
  rintro ⟨a,b,c,d,e⟩
  -- the three internal runs are singletons
  obtain ⟨i,hi⟩ := (bd_iff (show 1 ≤ y+1 by omega)).mpr (by
    rw [Nat.add_sub_cancel,a,b]; decide)
  have go (j t : ℕ) (hj : P j = t) (ne : k t ≠ k (t+1)) : k j = false ∧ P (j+1) = t+1 := by
    have h : k j = false := by
      by_contra g
      have := (SQ.run_len j).mp (by simpa using g)
      rw [hj] at this
      exact ne this.symm
    exact ⟨h,by rw [P_succ,h,hj]; rfl⟩
  have u := go i (y+1) hi (by rw [b,c]; decide)
  have v := go (i+1) (y+2) u.2 (by rw [c,d]; decide)
  have w := go (i+2) (y+3) v.2 (by rw [d,e]; decide)
  have g := no_111 i
  rw [u.1,v.1,w.1] at g
  simp at g

lemma no_21212 (y : ℕ) : ¬ (k y = true ∧ k (y+1) = false ∧ k (y+2) = true ∧
    k (y+3) = false ∧ k (y+4) = true) := by
  rintro ⟨a,b,c,d,e⟩
  obtain ⟨i,hi⟩ := (bd_iff (show 1 ≤ y+1 by omega)).mpr (by
    rw [Nat.add_sub_cancel,a,b]; decide)
  have go (j t : ℕ) (hj : P j = t) (ne : k t ≠ k (t+1)) : k j = false ∧ P (j+1) = t+1 := by
    have h : k j = false := by
      by_contra g
      have := (SQ.run_len j).mp (by simpa using g)
      rw [hj] at this
      exact ne this.symm
    exact ⟨h,by rw [P_succ,h,hj]; rfl⟩
  have u := go i (y+1) hi (by rw [b,c]; decide)
  have v := go (i+1) (y+2) u.2 (by rw [c,d]; decide)
  have w := go (i+2) (y+3) v.2 (by rw [d,e]; decide)
  have g := no_111 i
  rw [u.1,v.1,w.1] at g
  simp at g

lemma six (y : ℕ) :
    13*(P (y+6)-P y) ≤ 9*(P (P (y+6))-P (P y)) ∧
    9*(P (P (y+6))-P (P y)) ≤ 14*(P (y+6)-P y) := by
  have a := run_sum y
  have b := run_sum (y+1)
  have c := run_sum (y+2)
  have d := run_sum (y+3)
  have e := run_sum (y+4)
  have f := run_sum (y+5)
  have a' := P_succ y
  have b' := P_succ (y+1)
  have c' := P_succ (y+2)
  have d' := P_succ (y+3)
  have e' := P_succ (y+4)
  have f' := P_succ (y+5)
  have n1 := no_111 y
  have n2 := no_111 (y+1)
  have n3 := no_111 (y+2)
  have n4 := no_111 (y+3)
  have t1 := no_222 y
  have t2 := no_222 (y+1)
  have t3 := no_222 (y+2)
  have t4 := no_222 (y+3)
  have p1 := no_12121 y
  have p2 := no_12121 (y+1)
  have q1 := no_21212 y
  have q2 := no_21212 (y+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  simp only [Nat.bodd_succ] at *
  generalize k y = u0 at *
  generalize k (y+1) = u1 at *
  generalize k (y+2) = u2 at *
  generalize k (y+3) = u3 at *
  generalize k (y+4) = u4 at *
  generalize k (y+5) = u5 at *
  generalize y.bodd = s at *
  cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> cases u5 <;>
    simp at n1 n2 n3 n4 t1 t2 t3 t4 p1 p2 q1 q2 <;>
    cases s <;> simp [val] at a b c d e f a' b' c' d' e' f' <;> omega

lemma groups (y n : ℕ) :
    13*(P (y+6*n)-P y) ≤ 9*(P (P (y+6*n))-P (P y)) ∧
    9*(P (P (y+6*n))-P (P y)) ≤ 14*(P (y+6*n)-P y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := six (y+6*n)
    rw [show y+6*n+6 = y+6*(n+1) by omega] at h
    have a := P_mono (show y ≤ y+6*n by omega)
    have b := P_mono (show y+6*n ≤ y+6*(n+1) by omega)
    have c := P_mono a
    have d := P_mono b
    omega

lemma near (p : ℕ) : ∃ y, p ≤ P y ∧ P y ≤ p+1 := by
  by_cases h : bd p
  · obtain ⟨y,e⟩ := h; exact ⟨y,by omega,by omega⟩
  by_cases g : bd (p+1)
  · obtain ⟨y,e⟩ := g; exact ⟨y,by omega,by omega⟩
  have p1 : 1 ≤ p := by
    by_contra! z
    exact h ⟨0,by rw [show p = 0 by omega]; decide⟩
  rw [bd_iff p1] at h
  rw [bd_iff (by omega)] at g
  push Not at h g
  exfalso
  rw [Nat.add_sub_cancel] at g
  have u := no_111 (p-1)
  have v := no_222 (p-1)
  rw [show p-1+1 = p by omega,show p-1+2 = p+1 by omega,h,← g] at u v
  revert u v
  cases k p <;> simp

theorem band (pq : p ≤ q) :
    13*(q-p) ≤ 9*(P q-P p)+182 ∧ 9*(P q-P p) ≤ 14*(q-p)+252 := by
  have up {a b : ℕ} (h : a ≤ b) : P b-P a ≤ 2*(b-a) := by
    induction b, h using Nat.le_induction with
    | base => omega
    | succ b h ih => have := P_mono h; have := P_succ b; cases e : k b <;> simp [e,val] at this <;> omega
  obtain ⟨y,l,u⟩ := near p
  obtain ⟨z,l',u'⟩ := near q
  have yz : y ≤ z ∨ q ≤ p+1 := by
    by_contra! g
    have := P_mono (show z ≤ y by omega)
    have : P z ≠ P y := fun e => by have := P_strictMono.injective e; omega
    omega
  rcases yz with yz | small
  swap
  · have := up pq
    have := SQ.P_add_ge pq
    omega
  let n := (z-y)/6
  have s := groups y n
  have hn : y+6*n ≤ z := by unfold n; omega
  have hm : z-(y+6*n) ≤ 5 := by unfold n; omega
  have a := P_mono (show y ≤ y+6*n by omega)
  have b := P_mono hn
  have c := up hn
  have d := up b
  have e := P_mono a
  have f := P_mono b
  have g := up l
  have h := P_mono l
  have i := up l'
  have j := P_mono l'
  have o := P_mono pq
  omega

#print axioms band
end Kol.Pairs
