import ColShort
namespace Kol.Columns.Packed

theorem flexible_ok (t z : Word) (hz : z.length = 5) (d : ℕ)
    (w s : Word) (hw : w.length = t.length+d) (hs : s.length = 5)
    (h : (get (flexible t.length (code t) (code z) d) (code w)).testBit (code s) = true) :
    can (t ++ z) d (w ++ s) = true := by
  induction d generalizing w s with
  | zero =>
    have l := bound w
    rw [hw,Nat.add_zero] at l
    rw [flexible,atArr _ l] at h
    split at h
    · rename_i e
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      have a := uniqueCode hw (beq_iff_eq.mp e)
      have b := uniqueCode (hz.trans hs.symm) h
      rw [a,← b,can,beq_self_eq_true]
    · simp at h
  | succ d ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      have l := bound (b::w)
      rw [hw,← Nat.add_assoc] at l
      rw [List.length_cons,← Nat.add_assoc,Nat.succ.injEq] at hw
      rw [flexible,atArr _ l,advance] at h
      simp only [Nat.testBit_or,Bool.or_eq_true] at h
      rw [List.cons_append,can]
      simp only [Bool.or_eq_true]
      rcases h with (ab|p)|p
      · rw [combine,half,Nat.testBit_or,Bool.or_eq_true] at ab
        rcases ab with f|f
        · exact .inl (.inl (.inr (ih _ _ hw hs f)))
        · have a : get (transitions (t.length+d)) (code (b::w)) = edge w b := by
            rw [edge,hw,code]
          obtain ⟨u,v,l',m,e,r,q⟩ := edge_ok w b s hs
          rw [a,pull_ok (perm_lt _) (small hs),r,q] at f
          rw [e]
          exact .inl (.inr (ih _ _ (l'.trans hw) m f))
      · obtain ⟨u,v,l',m,e,r⟩ := shortHit (t.length+d) (b::w) s (by simp [hw]) hs _ p
        rw [List.cons_append] at e
        rw [List.length_append,hz,show t.length+5+d = t.length+d+5 by omega,e]
        exact .inl (.inl (.inl (ih _ _ l' m r)))
      · rw [← hw] at p
        obtain ⟨u,v,l',m,e,r⟩ := backHit b w s hs _ p
        rw [e]
        exact .inr (ih _ _ (l'.trans hw) m r)

#print axioms flexible_ok
end Kol.Columns.Packed
