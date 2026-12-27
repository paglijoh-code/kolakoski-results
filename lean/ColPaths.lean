import ColAction

namespace Kol.Columns.Packed

lemma atArr {n i : ℕ} (f : ℕ → ℕ) (l : i < n) :
    get (arr n f) i = f i := by
  rw [get,arr,entry _ l,Option.getD_some]

theorem marked_ok {t z : Word} (ht : t.length = 8) (hz : z.length = 5)
    (d : ℕ) (w s : Word) (hw : w.length = 8+d) (hs : s.length = 5)
    (h : (get (marked (code t) (code z) d) (code w)).testBit (code s) = true) :
    Path d (w ++ s) (t ++ z) := by
  induction d generalizing w s with
  | zero =>
    have l : code w < 256 := by simpa [hw] using bound w
    rw [marked,atArr _ l] at h
    split at h
    · rename_i e
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      have a := uniqueCode (hw.trans ht.symm) (beq_iff_eq.mp e)
      have b := uniqueCode (hz.trans hs.symm) h
      subst w s
      exact ⟨[],rfl,rfl⟩
    · simp at h
  | succ d ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      have l := bound (b::w)
      rw [hw,← Nat.add_assoc] at l
      rw [List.length_cons,← Nat.add_assoc,Nat.succ.injEq] at hw
      have a : get (transitions (8+d)) (code (b::w)) = edge w b := by
        rw [edge,hw,code]
      rw [marked,atArr _ l,combine,half,a,Nat.testBit_or,Bool.or_eq_true] at h
      rw [List.cons_append,splitPath]
      rcases h with h|h
      · exact .inl (ih _ _ hw hs h)
      · obtain ⟨u,v,l',m,f,r,p⟩ := edge_ok w b s hs
        rw [pull_ok (perm_lt _) (small hs),r,p] at h
        rw [f]
        exact .inr (ih _ _ (l'.trans hw) m h)

#print axioms marked_ok
end Kol.Columns.Packed
