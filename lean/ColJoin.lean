import ColMeet
import ColFour

namespace Kol.Columns.Packed

lemma joined (u : Word) (l : u.length = 13) (i : ℕ)
    (e : code (u.take 8) = i%256) (f : code (u.drop 8) = i/256)
    (a : halfRun i 0 = true) (b : halfRun i 1 = true) : Fixed u := by
  have ht : (u.take 8).length = 8 := by simp [l]
  have hz : (u.drop 8).length = 5 := by simp [l]
  unfold halfRun at a b
  rw [← e,← f] at a b
  intro v h
  let w := v.take 25
  let s := v.drop 25
  have hw : w.length = 8+17 := by simp [w,h]
  have hs : s.length = 5 := by simp [s,h]
  have m := bound w
  rw [hw] at m
  have p : Path 29 (ones 12 ++ (w ++ s)) (u.take 8 ++ u.drop 8) := by
    by_cases r : code w < 16777216
    · exact chunk_ok ht hz 17 12 _ _ a w s hw hs (by simp) r
    · exact chunk_ok ht hz 17 12 _ _ b w s hw hs (by omega) (by omega)
  rw [List.take_append_drop,List.take_append_drop] at p
  exact p

#print axioms joined
end Kol.Columns.Packed
