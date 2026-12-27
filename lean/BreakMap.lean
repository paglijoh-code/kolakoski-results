import BreakMove

/-! Locate the central cut and transport the original left endpoint through reflections. -/
namespace Kol.Breaks
open Kol.Seeds Kol.ReturnPads Kol.FirstStart Kol.ReturnGaps
variable {s t : Bool} {i y a b u v x z c d : ℕ}

lemma middle_bounds (n j : ℕ) : left^[j] n ≤ P^[j] n ∧ P^[j] n ≤ right^[j] n := by
  induction j with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply',left,right]
    exact ⟨(Nat.sub_le _ _).trans (P_mono ih.1),(P_mono ih.2).trans (Nat.le_succ _)⟩

theorem centre (hy : 3 < y) (h : Hit s i y) :
    if s then right^[i] y + left^[i] 3 = P^[i] y + P^[i] 3
    else left^[i] y + P^[i] 3 = P^[i] y + left^[i] 3 := by
  induction i with
  | zero => cases s <;> rfl
  | succ i ih =>
    have p := smaller h (Nat.le_succ i)
    have eq := ih p
    obtain ⟨l,r⟩ := middle_bounds 3 i
    have pos := grows (show 3 ≤ 3 by decide) i
    have pos' := grows hy.le i
    have := le_P (left^[i] 3)
    have := le_P (left^[i] y)
    have j := P_eq_add l
    obtain ⟨c,d,lc,cd,rd,e,f⟩ := shift_piece (band hy p).1 (iter_order le_rfl i)
      le_rfl l r
    have k := P_eq_add cd
    rw [e] at k
    simp only [Function.iterate_succ_apply',right,left]
    cases s
    · simp only [Bool.false_eq_true,ite_false,orient] at f eq k ⊢
      rw [show c = left^[i] y by omega,show d = P^[i] y by omega] at k
      omega
    · simp only [ite_true,orient,RO.valsum_reverse] at f eq k ⊢
      rw [show d = right^[i] y by omega,show c = P^[i] y by omega] at k
      omega

lemma mark_iff (f : if s then c+z = v+a ∧ d+x = v+a else c+a = u+x ∧ d+a = u+z) :
    mark (s ^^ t) c d = mark t x z ↔ mark s u v = a.bodd := by
  have aux : ∀ p q r m s t : Bool, (p ^^ q) = (r ^^ m) →
      ((p ^^ (s ^^ t)) = (q ^^ t) ↔ (r ^^ s) = m) := by decide
  cases s <;> cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true] at f
  all_goals unfold mark
  · apply aux c.bodd x.bodd u.bodd a.bodd false false
    have e := congrArg Nat.bodd f.1
    rw [Nat.bodd_add,Nat.bodd_add] at e
    exact (show ∀ p m r q : Bool, (p ^^ m) = (r ^^ q) → (p ^^ q) = (r ^^ m) by decide) _ _ _ _ e
  · apply aux d.bodd z.bodd u.bodd a.bodd false true
    have e := congrArg Nat.bodd f.2
    rw [Nat.bodd_add,Nat.bodd_add] at e
    exact (show ∀ p m r q : Bool, (p ^^ m) = (r ^^ q) → (p ^^ q) = (r ^^ m) by decide) _ _ _ _ e
  · apply aux d.bodd x.bodd v.bodd a.bodd true false
    simpa only [Nat.bodd_add] using congrArg Nat.bodd f.2
  · apply aux c.bodd z.bodd v.bodd a.bodd true true
    simpa only [Nat.bodd_add] using congrArg Nat.bodd f.1

theorem move {w : Word} (hy : 3 < y) (h : Hit s i y)
    (l : left^[i] 3 ≤ x) (m : x ≤ z) (r : z ≤ right^[i] 3)
    (word : seg x z = orient t w) :
    ∃ c d, left^[i] y ≤ c ∧ c ≤ d ∧ d ≤ right^[i] y ∧
      seg c d = orient (s ^^ t) w ∧ (mark (s ^^ t) c d = mark t x z ↔ Hit s (i+1) y) ∧
      (if s then c+z = P^[i] y + P^[i] 3 ∧ d+x = P^[i] y + P^[i] 3
       else c+P^[i] 3 = P^[i] y+x ∧ d+P^[i] 3 = P^[i] y+z) := by
  obtain ⟨c,d,a,b,g,e,f⟩ := shift_piece (band hy h).1 (iter_order le_rfl i) l m r
  refine ⟨c,d,a,b,g,?_,(mark_iff f).trans (band hy h).2.symm,?_⟩
  · rw [e,word]
    cases s <;> cases t <;> simp [orient]
  · have p := centre hy h
    cases s <;> simp only [ite_true,Bool.false_eq_true,ite_false] at p f ⊢ <;> omega

#print axioms move
end Kol.Breaks
