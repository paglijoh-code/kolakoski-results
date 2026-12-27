import ColTrace
namespace Kol.Columns.Packed

lemma expand_eq (c : Bool) (v : Word) : expandRow c v = E c v := by
  induction v generalizing c with
  | nil => rfl
  | cons b v ih => rw [expandRow,E,ih]; rfl

lemma firstTest {d e : ℕ} {t v w : Word} (l : w.length = t.length+d+e)
    (h : walk t d v (w.take (t.length+d)) = true) :
    test t d e v w = true := by
  cases e with
  | zero =>
    rw [List.take_of_length_le (by omega)] at h
    exact h
  | succ e => rw [test,Bool.or_eq_true]; exact .inl h

lemma extra_ok (t z : Word) (hz : z.length = 5) (d e : ℕ) (v w : Word)
    (l : w.length = (t ++ z).length+d+e)
    (h : extra (transitions (t.length+d)) (marks t z d) (t.length+d) e v w = true) :
    test (t ++ z) d e v w = true := by
  induction e generalizing v w with
  | zero => simp [extra] at h
  | succ e ih =>
    have b : w.tail.length = (t ++ z).length+d+e := by simp [l]
    rw [test,Bool.or_eq_true]
    apply Or.inr
    rw [extra] at h
    simp only [expand_eq,Bool.or_eq_true] at h
    rcases h with p|p
    · apply firstTest b
      have m : (t ++ z).length+d = t.length+d+5 := by rw [List.length_append,hz]; omega
      rw [m,List.take_add]
      have i : (w.tail.take (t.length+d)).length = t.length+d := by rw [List.length_take,b,m]; omega
      have j : ((w.tail.drop (t.length+d)).take 5).length = 5 := by
        rw [List.length_take,List.length_drop,b,m]; omega
      exact traced t z hz d _ _ _ i j p
    · exact ih _ _ b p

lemma cover_ok (t z : Word) (hz : z.length = 5) (d e : ℕ)
    (v w s u : Word) (hw : w.length = t.length+d) (hs : s.length = 5) (hu : u.length = e)
    (h : coversAt (transitions (t.length+d)) (marks t z d) (t.length+d) e v (code w) = true) :
    test (t ++ z) d e v (w ++ s ++ u) = true := by
  have k : (t ++ z).length+d = (w ++ s).length := by simp [hw,hs,hz]; omega
  have l : (w ++ s ++ u).length = (t ++ z).length+d+e := by rw [List.length_append,hu,k]
  let m := traceRow (transitions (t.length+d)) (marks t z d) v (code w) 0 0
  have init (p : m.testBit (code s) = true) : test (t ++ z) d e v (w ++ s ++ u) = true := by
    apply firstTest l
    rw [k,List.take_append_length]
    exact traced t z hz d v w s hw hs p
  rw [coversAt,Bool.or_eq_true] at h
  rcases h with a|a
  · apply init
    have f : m = full := beq_iff_eq.mp a
    rw [f]
    exact all_set (small hs)
  · rw [List.all_eq_true] at a
    have p := a _ (List.mem_range.mpr (small hs))
    rw [Bool.or_eq_true] at p
    rcases p with p|p
    · exact init p
    · rw [List.all_eq_true] at p
      have b := p u (by rw [← hu]; exact fronts_complete u)
      have x := digits_ok w
      have y := digits_ok s
      rw [hw] at x
      rw [hs] at y
      rw [x,y] at b
      exact extra_ok t z hz d e v _ l b

#print axioms cover_ok
end Kol.Columns.Packed
