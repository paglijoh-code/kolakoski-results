import ColRowProof

namespace Kol.Columns

lemma fronts_complete (w : Word) : w ∈ fronts w.length := by
  induction w with
  | nil => simp [fronts]
  | cons b w ih =>
    rw [List.length_cons,fronts,List.mem_flatMap]
    exact ⟨w,ih,by cases b <;> simp⟩

theorem sweep_ok (t : Word) (d p m : ℕ)
    (h : sweep t.length (code t) d p m = true) :
    Transfer (ones p) (m+(t.length+d)) (d+(p+m)) t := by
  intro s l
  let u := s.take m
  let w := s.drop m
  have len : w.length = t.length+d := by simp [w,l]
  have lu : u.length = m := by simp [u,l]
  have b := bound w
  rw [len] at b
  rw [sweep,Array.all_eq_true] at h
  have e := h (code w) (by rw [Array.size_ofFn]; exact b)
  rw [Array.getElem_ofFn,id_eq,List.all_eq_true] at e
  have j := fronts_complete u
  rw [lu] at j
  have f := e (row (ones p ++ u)) (List.mem_map.mpr ⟨u,j,rfl⟩)
  have z := row_ok t d (ones p ++ u) w (scan_ok t d _ w len f)
  rw [List.length_append,lu,show (ones p).length = p by simp [ones],List.append_assoc,
    show u ++ w = s from List.take_append_drop _ _] at z
  exact z

#print axioms sweep_ok
end Kol.Columns
