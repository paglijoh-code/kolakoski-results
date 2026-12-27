import RestartParse

/-! prefix-restart: block lengths and the signed count. -/
namespace Kol.Restart
open List Function
variable {x y z i j a b n m s : ℕ}

/-- The sign of a letter: +1 for 2, -1 for 1. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

lemma d_app (u v : List Bool) : d (u++v) = d u+d v := by
  unfold d; rw [count_append,count_append]; push_cast; ring

lemma d_one (b : Bool) : d [b] = sg b := by cases b <;> decide

lemma d_shift (h : a ≤ b) : d (seg (a+1) (b+1)) = d (seg a b)-sg (k a)+sg (k b) := by
  have e : seg a (a+1) ++ seg (a+1) (b+1) = seg a b ++ seg b (b+1) := by
    rw [seg_append (by omega) (by omega),seg_append h (by omega)]
  have f := congrArg d e
  rw [d_app,d_app,seg_single,seg_single,d_one,d_one] at f
  omega

lemma form (h : a ≤ b) : d (seg (U a) (U b)) =
    d (E (P a).bodd (E a.bodd (seg a b)))-sg (P a).bodd+sg (P b).bodd := by
  unfold U
  rw [d_shift (P_mono (P_mono h)),k_P,k_P,E_seg h,E_seg (P_mono h)]

lemma sign (n : ℕ) : (-1 : ℤ)^n = -sg n.bodd := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ,ih,Nat.bodd_succ]; cases n.bodd <;> rfl

lemma word1 (z : ℕ) : seg z (z+1) = [k z] := seg_single z
lemma word2 (z : ℕ) : seg z (z+2) = [k z,k (z+1)] := by
  rw [seg_cons (by omega),seg_cons (by omega),show z+1+1 = z+2 by omega,seg_self]
lemma word3 (z : ℕ) : seg z (z+3) = [k z,k (z+1),k (z+2)] := by
  rw [seg_cons (by omega),seg_cons (by omega),seg_cons (by omega),
    show z+1+1 = z+2 by omega,show z+2+1 = z+3 by omega,seg_self]

lemma third (h : k z = true) (h' : k (z+1) = true) : k (z+2) = false := by
  rcases FC.no_222 z with t|t|t
  · rw [h] at t; exact absurd t (by decide)
  · rw [h'] at t; exact absurd t (by decide)
  · exact t

/-- The indices counted in statement 3. -/
def terms (z : ℕ) : Finset ℕ := (Finset.Ico z (H z)).filter fun t => t.bodd = false ∧ k t = false

lemma mem_terms : i ∈ terms z ↔ (z ≤ i ∧ i < H z) ∧ i.bodd = false ∧ k i = false := by
  unfold terms; rw [Finset.mem_filter,Finset.mem_Ico]

/-- Statement 3: the signed count of 2s minus 1s in one step, with at most one summand. -/
theorem signed (z : ℕ) : d (seg (U z) (U (H z))) = ∑ t ∈ terms z, (-1 : ℤ)^P t ∧
    (terms z).card ≤ 1 := by
  obtain ⟨h2,h3,h1⟩ := H_values z
  rw [form (H_gt z).le]
  by_cases c : z.bodd = false ∧ k z = true
  · obtain ⟨o,h⟩ := c
    have p1 := P_two h
    have o1 : (z+1).bodd = true := by rw [Nat.bodd_succ,o]; rfl
    cases g : k (z+1)
    · have e := h2 o h g
      have p2 : P (z+2) = P z+3 := by rw [show z+2 = z+1+1 by omega,P_one g,p1]
      have em : terms z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
        obtain ⟨⟨a,b⟩,c,q⟩ := mem_terms.1 hi
        rw [e] at b
        obtain rfl|rfl : i = z ∨ i = z+1 := by omega
        · rw [h] at q; exact absurd q (by decide)
        · rw [o1] at c; exact absurd c (by decide)
      rw [em,e,word2,h,g,o,p2,Nat.bodd_add]
      refine ⟨?_,by simp⟩
      cases (P z).bodd <;> decide
    · have e := h3 o h g
      have g2 := third h g
      have p2 : P (z+2) = P z+4 := by rw [show z+2 = z+1+1 by omega,P_two g,p1]
      have p3 : P (z+3) = P z+5 := by rw [show z+3 = z+2+1 by omega,P_one g2,p2]
      have o2 : (z+2).bodd = false := by rw [Nat.bodd_add,o]; rfl
      have em : terms z = {z+2} := by
        ext i
        rw [mem_terms,Finset.mem_singleton,e]
        constructor
        · rintro ⟨⟨a,b⟩,c,q⟩
          obtain rfl|rfl|rfl : i = z ∨ i = z+1 ∨ i = z+2 := by omega
          · rw [h] at q; exact absurd q (by decide)
          · rw [o1] at c; exact absurd c (by decide)
          · rfl
        · rintro rfl; exact ⟨⟨by omega,by omega⟩,o2,g2⟩
      rw [em,e,word3,h,g,g2,o,p3,Finset.sum_singleton,sign,p2,Nat.bodd_add,Nat.bodd_add]
      refine ⟨?_,by simp⟩
      cases (P z).bodd <;> decide
  · have e := h1 c
    rw [e,word1,P_succ,Nat.bodd_add]
    by_cases q : z.bodd = false ∧ k z = false
    · have em : terms z = {z} := by
        ext i
        rw [mem_terms,Finset.mem_singleton,e]
        constructor
        · rintro ⟨⟨a,b⟩,-⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl,by omega⟩,q⟩
      rw [em,Finset.sum_singleton,sign,q.1,q.2]
      refine ⟨?_,by simp⟩
      cases (P z).bodd <;> decide
    · have o : z.bodd = true := by
        cases o : z.bodd
        · cases h : k z
          · exact (q ⟨o,h⟩).elim
          · exact (c ⟨o,h⟩).elim
        · rfl
      have em : terms z = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
        obtain ⟨⟨a,b⟩,c2,-⟩ := mem_terms.1 hi
        rw [e] at b
        obtain rfl : i = z := by omega
        rw [o] at c2; exact absurd c2 (by decide)
      rw [em,o]
      refine ⟨?_,by simp⟩
      cases (P z).bodd <;> cases k z <;> decide

/-- After the first match, every match has length 1, 2, 4 or 7. -/
lemma length_D (i : ℕ) : ∃ l, F (D i) = D i+l ∧ (l = 1 ∨ l = 2 ∨ l = 4 ∨ l = 7) := by
  obtain ⟨s,a,b⟩ := exists_run i
  by_cases e : P s = i
  · subst e
    have st : F (D (P s)) = U (H s) := step s
    have len : P (P (H s)) = P (P s)+valsum (E s.bodd (seg s (H s))) := by
      rw [E_seg (H_gt s).le]; exact P_eq_add (P_mono (H_gt s).le)
    refine ⟨valsum (E s.bodd (seg s (H s))),by rw [st]; unfold U D; omega,?_⟩
    obtain ⟨h2,h3,h1⟩ := H_values s
    by_cases c : s.bodd = false ∧ k s = true
    · cases g : k (s+1)
      · rw [h2 c.1 c.2 g,word2,c.1,c.2,g]; decide
      · rw [h3 c.1 c.2 g,word3,c.1,c.2,g,third c.2 g]; decide
    · rw [h1 c,word1]
      revert c
      cases s.bodd <;> cases k s <;> decide
  · have two : k s = true := by
      by_contra h
      have := P_one (by simpa using h)
      omega
    have ps := P_two two
    have ei : i = P s+1 := by omega
    have l1 := k_P_succ two
    have l2 := k_P (s+1)
    rw [ps,Nat.bodd_succ] at l2
    rw [ei]
    refine ⟨val (k (P s+1)),?_,by cases k (P s+1) <;> decide⟩
    have q := P_succ (P s+1)
    have w : F (D (P s+1)) = D (P s+1+1) := by
      cases o : s.bodd <;> rw [o] at l1 l2
      · exact row12 l1 l2
      · exact row21 l1 l2
    rw [w]
    unfold D
    omega

/-- The abstract: after the initial match, successive lengths are 1, 2, 4 or 7. -/
theorem lengths (hy : 1 ≤ y) (n : ℕ) : ∃ l, F^[n+2] y = F^[n+1] y+l ∧
    (l = 1 ∨ l = 2 ∨ l = 4 ∨ l = 7) := by
  have ex : ∀ n, ∃ j, F^[n+1] y = D j := by
    intro n
    induction n with
    | zero => exact to_D hy
    | succ n ih =>
      obtain ⟨j,h⟩ := ih
      rw [iterate_succ_apply',h]
      exact to_D (by unfold D; omega)
  obtain ⟨j,h⟩ := ex n
  rw [show n+2 = n+1+1 by omega,iterate_succ_apply',h]
  exact length_D j

end Kol.Restart
#print axioms Kol.Restart.signed
#print axioms Kol.Restart.lengths
