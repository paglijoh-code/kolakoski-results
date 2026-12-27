import ColMirror
namespace Kol.Columns.Packed

lemma concatCode (w s : Word) : code (w ++ s) = code w + 2^w.length * code s := by
  induction w with
  | nil => simp [code]
  | cons b w ih =>
    rw [List.cons_append,code,ih,List.length_cons,pow_succ,code]
    ring

lemma prefixCode (w : Word) (n : ℕ) : code (w.take n) = code w % 2^n := by
  by_cases h : n ≤ w.length
  · have f := concatCode (w.take n) (w.drop n)
    have l := bound (w.take n)
    rw [List.take_append_drop,List.length_take,min_eq_left h] at f
    rw [List.length_take,min_eq_left h] at l
    rw [f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  · rw [List.take_of_length_le (by omega),Nat.mod_eq_of_lt]
    exact (bound w).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma shortHit (n : ℕ) (w s : Word) (l : w.length = n+1) (hs : s.length = 5) (r : A)
    (p : (remap (code w/2^n) (get r (code w%2^n))).testBit (code s) = true) :
    ∃ u v : Word, u.length = n ∧ v.length = 5 ∧
      (w ++ s).take (n+5) = u ++ v ∧ (get r (code u)).testBit (code v) = true := by
  have drop : (w.drop n).length = 1 := by simp [l]
  obtain ⟨b,e⟩ := List.length_eq_one_iff.mp drop
  let u := w.take n
  have hu : u.length = n := by simp [u,l]
  have j : w = u ++ [b] := by rw [← e]; exact (List.take_append_drop _ _).symm
  have k : code w / 2^n = b.toNat := by
    have h := bound u
    rw [hu] at h
    conv => lhs; rw [j,concatCode,hu]
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h]
    simp [code]
  have t : code (b::s.take 4) = change b.toNat (code s) := by
    rw [code,prefixCode,change,ite_eq_left (by cases b <;> decide),Nat.add_comm]; rfl
  refine ⟨u,b::s.take 4,hu,by simp [hs],?_,?_⟩
  · conv => lhs; rw [j,List.append_assoc,List.singleton_append]
    rw [← hu,List.take_length_add_append]; rfl
  · rw [t,← remap_ok (by cases b <;> decide) (small hs),← k]
    unfold u; rw [prefixCode]; exact p

#print axioms shortHit
end Kol.Columns.Packed
