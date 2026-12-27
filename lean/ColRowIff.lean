import ColRowProof
namespace Kol.Columns

lemma forwardRow (t : Word) (d : ℕ) (v : Word) (b : Bool) (w : Word)
    (p : Along (fun u => Path (d+1) u t) v (b::w)) :
    Along (fun u => Path d u t) (stretchRow b v) w := by
  induction v generalizing b w with
  | nil =>
    rw [stretchRow,Along,Along]
    exact (splitPath _ _ _ _).mp p
  | cons c cs ih =>
    rw [Along,crossOne] at p
    rcases p with h|h
    · rcases (splitPath _ _ _ _).mp h with q|q
      · exact startAlong (Q := fun u => Path d u t) q _
      · cases c
        · exact Or.inr (startAlong (Q := fun u => Path d u t) q (stretchRow (!b) cs))
        · exact Or.inr (Or.inl q)
    · cases c
      · exact Or.inr (ih _ _ h)
      · exact Or.inr (Or.inr (ih _ _ h))

theorem row_iff (t : Word) (d : ℕ) (p w : Word) :
    Path (d+p.length) (p ++ w) t ↔ Along (fun u => Path d u t) (row p) w := by
  refine ⟨?_,row_ok _ _ _ _⟩
  induction p using List.reverseRecOn generalizing d w with
  | nil => exact fun h => h
  | append_singleton p b ih =>
    intro h
    rw [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,
      show d+(p.length+1) = d+1+p.length by omega] at h
    rw [show row (p ++ [b]) = stretchRow b (row p) by simp [row]]
    exact forwardRow _ _ _ _ _ (ih _ _ h)

theorem exactRow (t p w : Word) :
    Path p.length (p ++ w) t ↔ Along (fun u => u = t) (row p) w := by
  have q : (fun u => Path 0 u t) = fun u => u = t := by
    funext u
    apply propext
    constructor
    · rintro ⟨r,e,h⟩
      simp at e
      subst r
      exact h
    · exact fun h => ⟨[],rfl,h⟩
  simpa only [Nat.zero_add,q] using row_iff t 0 p w

#print axioms exactRow
end Kol.Columns
