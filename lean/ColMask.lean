import ColTable
namespace Kol.Columns

def Path (d : ℕ) (w t : Word) := ∃ rs : Word, rs.length = d ∧ run rs w = t

lemma splitPath (d : ℕ) (b : Bool) (w t : Word) :
    Path (d+1) (b::w) t ↔ Path d w t ∨ Path d (Bf [b] w) t := by
  constructor
  · rintro ⟨rs,l,e⟩
    cases rs with
    | nil => simp at l
    | cons r rs =>
      simp only [List.length_cons,Nat.succ.injEq] at l
      cases r
      · exact Or.inl ⟨rs,l,e⟩
      · exact Or.inr ⟨rs,l,e⟩
  · rintro (⟨rs,l,e⟩|⟨rs,l,e⟩)
    · exact ⟨false::rs,by simp [l],e⟩
    · exact ⟨true::rs,by simp [l],e⟩

lemma masks_ok (t w : Word) (d : ℕ) (h : w.length = t.length+d) :
    ((masks t.length d)[code w]?.getD 0).testBit (code t) = true ↔ Path d w t := by
  have l := bound w
  rw [h] at l
  induction d generalizing w with
  | zero =>
    rw [masks,entry _ l,Option.getD_some,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
    constructor
    · intro e
      exact ⟨[],rfl,uniqueCode h e⟩
    · rintro ⟨r,hr,e⟩
      simp at hr
      subst r
      change w = t at e
      exact congrArg code e
  | succ d ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons,← Nat.add_assoc,Nat.succ.injEq] at h
      have z := tab_ok w b
      rw [h] at z
      have k : code (b::w)/2 = code w := by cases b <;> simp [code]; omega
      rw [masks,entry _ l,Option.getD_some]
      change (unite _ _ (code (b::w))).testBit _ = true ↔ _
      rw [unite,k,code,z,Option.getD_some,Nat.testBit_or,
        Bool.or_eq_true,splitPath]
      exact or_congr (ih w h (by rw [← h]; exact bound _))
        (ih _ (by rw [Bf_length,h]) (by simpa [Bf_length,h] using bound (Bf [b] w)))

#print axioms masks_ok
end Kol.Columns
