import ColFastProof
namespace Kol.Columns

lemma Path.prefix {d : ℕ} {w t : Word} (p : Path d w t) (s : Word) :
    Path (d+s.length) (s ++ w) t := by
  induction s with
  | nil => exact p
  | cons b s ih =>
    rw [List.cons_append,List.length_cons,← Nat.add_assoc,splitPath]
    exact Or.inl ih

lemma both_ok (t : Word) (d m k : ℕ) (w : Word) (l : w.length = t.length+d+k)
    (p : both (tableFor t d) (base t d) m k (code w) = true)
    (s : Word) (e : s.length = m) : Path (d+k+m) (s ++ w) t := by
  induction m generalizing k w s with
  | zero => simp [both] at p
  | succ m ih =>
    obtain ⟨u,b,rfl⟩ : ∃ u : Word, ∃ b : Bool, s = u ++ [b] := by
      cases s using List.reverseRecOn with
      | nil => simp at e
      | append_singleton u b => exact ⟨u,b,rfl⟩
    simp only [List.length_append,List.length_singleton,Nat.succ.injEq] at e
    rw [List.append_assoc,List.singleton_append]
    rw [both,Bool.and_eq_true] at p
    have f : (findHit (tableFor t d) (base t d) k (up (tableFor t d) k (code (b::w))) ||
        both (tableFor t d) (base t d) m (k+1) (code (b::w))) = true := by
      cases b
      · exact p.1
      · exact p.2
    rw [Bool.or_eq_true] at f
    rcases f with g|g
    · have h : up (tableFor t d) k (code (b::w)) = code (Bf [b] w) := up_ok _ _ _ _ l
      rw [h,find_ok t _ d k (by rw [Bf_length,l])] at g
      have a := ((splitPath (d+k) b w t).mpr (.inr g)).prefix u
      rwa [show d+k+1+u.length = d+k+(m+1) by omega] at a
    · have r := ih (k+1) (b::w) (by simp [l,Nat.add_assoc]) g u e
      rwa [show d+(k+1)+m = d+k+(m+1) by omega] at r

theorem verify_ok (t : Word) (d m : ℕ) (p : verify t.length (code t) d m = true) :
    Transfer [] (t.length+d+m) (d+m) t := by
  intro s hs
  let w := s.drop m
  have l : w.length = t.length+d := by simp [w,hs]
  have r := bound w
  rw [l] at r
  rw [verify,Array.all_eq_true] at p
  have e := p (code w) (by rw [Array.size_ofFn]; exact r)
  rw [Array.getElem_ofFn,id_eq,Bool.or_eq_true] at e
  have u : (s.take m).length = m := by simp [hs]
  change Path (d+m) s t
  rcases e with g|g
  · have a := ((hits_ok t w d l).mp g).prefix (s.take m)
    rwa [u,show s.take m ++ w = s by exact List.take_append_drop _ _] at a
  · have a := both_ok t d m 0 w l g (s.take m) u
    rwa [show s.take m ++ w = s by exact List.take_append_drop _ _] at a

#print axioms verify_ok
end Kol.Columns
