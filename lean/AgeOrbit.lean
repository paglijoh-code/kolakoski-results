import AgeWhole

/-! From one exact later mark to two marked cuts with room between them. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}
variable {h g u v : ℕ}

def Tie (a x : ℕ) := ∀ n, phs n a = phs n x

lemma bracket (ha : 3 ≤ a) (ax : a ≤ x) :
    ∃ i, L a i ≤ x ∧ x < L a (i+1) := by
  have h : ∃ n, x < L a n := ⟨x+1,by have := LL ha (x+1); omega⟩
  have t := Nat.find_spec h
  generalize e : Nat.find h = n at t
  cases n with
  | zero => exact (ax.not_gt t).elim
  | succ n =>
    exact ⟨n,le_of_not_gt (Nat.find_min h (by omega : n < Nat.find h)),t⟩

lemma seedBands (s : a = 3 ∨ a = 5) :
    L a 1 = a+1 ∧ (∀ i ≥ 1, L a (i+1) ≤ R a 0 i) ∧
      (∀ i ≥ 4, L a (i+2) ≤ R a 0 i) := by
  have step (i j : ℕ) (t : L a (i+j) ≤ R a 0 i) (n : ℕ) (hn : i ≤ n) :
      L a (n+j) ≤ R a 0 n := by
    induction n, hn using Nat.le_induction with
    | base => exact t
    | succ n _ ih =>
      rw [show n+1+j = n+j+1 by omega,Ls,Rs]
      have := P_mono ih
      unfold left right; omega
  refine ⟨?_,step 1 1 ?_,step 4 2 ?_⟩ <;> rcases s with rfl|rfl <;> decide

lemma placeTie (l : L a i ≤ x) (r : x ≤ R a 0 i) (t : Tie a x) :
    Place a 0 i x := ⟨l,r,by simp [seg_self],t⟩

theorem shared (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) (B : ℕ) :
    ∃ i y, 0 < i ∧ B ≤ y ∧ Place a 0 i y ∧ Place a 0 (i+1) y := by
  have ha : 3 ≤ a := by omega
  obtain ⟨eq,r,h⟩ := seedBands s
  obtain ⟨k,l,u⟩ := bracket ha ax.le
  have pos : 1 ≤ k := by
    by_contra! t
    rw [show k = 0 by omega,Nat.zero_add] at u
    omega
  have p := placeTie l (u.le.trans (r k pos)) tie
  obtain ⟨n,hn,y,q⟩ := late ha pos (show HasAge a 0 k from ⟨x,p⟩) (B+L a 5)
  have b := LL ha n
  have low := q.lo
  obtain ⟨j,l',u'⟩ := bracket ha (show a ≤ y by omega)
  have big : 5 ≤ j := by
    by_contra! lt
    have := Lmono ha (show j+1 ≤ 5 by omega)
    omega
  have right := h (j-1) (by omega)
  rw [show j-1+2 = j+1 by omega] at right
  refine ⟨j-1,y,by omega,by omega,placeTie ((Lmono ha (Nat.sub_le j 1)).trans l')
    (u'.le.trans right) q.bits,?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact placeTie l' (u'.le.trans (r j (by omega))) q.bits

theorem occupied (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ N, ∀ n ≥ N, HasAge a 0 n := by
  obtain ⟨i,y,hi,_,p,q⟩ := shared s ax tie 0
  have ha : 3 ≤ a := by omega
  refine ⟨i*i,?_⟩
  intro n hn
  have l : i ≤ n/i := (Nat.le_div_iff_mul_le hi).mpr hn
  have r := Nat.mod_lt n hi
  have z : n = (n/i-n%i)*i + (n%i)*(i+1) := by
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_one]
    have le := Nat.mul_le_mul_right i (show n%i ≤ n/i by omega)
    have := Nat.mod_add_div n i
    rw [Nat.mul_comm i] at this
    omega
  rw [z]
  exact additive ha (multiples ha ⟨y,p⟩ (n/i-n%i)) (multiples ha ⟨y,q⟩ (n%i))

theorem twin (s : a = 3 ∨ a = 5) (ax : a < x) (tie : Tie a x) :
    ∃ m > 0, ∃ y z, Place a 0 m y ∧ Place a 0 m z ∧ y+12 ≤ z := by
  obtain ⟨i,y,hi,hy,p,q⟩ := shared s ax tie (a+36)
  have ha : 3 ≤ a := by omega
  have l := plus ha (Nat.succ_pos i) q p
  have r := plus ha hi p q
  rw [Nat.add_comm (i+1) i] at r
  refine ⟨_,by omega,_,_,l,r,?_⟩
  have h : 36 ≤ delta a y i := by
    clear hi p q l r
    induction i with
    | zero => change 36 ≤ y-a; omega
    | succ i ih =>
      have := increase (show a+3 ≤ y by omega) i
      omega
  have b := expand (P_iter_mono i (show a ≤ y by omega))
  unfold delta at h ⊢
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  omega

#print axioms twin
#print axioms occupied
end Kol.Ages
