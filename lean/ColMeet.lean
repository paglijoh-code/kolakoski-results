import ColPaths

namespace Kol.Columns.Packed

lemma all_set {j : ℕ} (h : j < 32) : full.testBit j = true := by
  have e : ∀ i : Fin 32, full.testBit i.val = true := by decide +kernel
  exact e ⟨j,h⟩

/-- Follow one initial suffix through the accumulated permutation until
its bit enters the union. The terminal cut has no outgoing letter. -/
lemma visit_ok {t z : Word} (ht : t.length = 8) (hz : z.length = 5)
    (d : ℕ) (v : Word) (j : ℕ) (hj : j < 32)
    (w s : Word) (hw : w.length = 8+d) (hs : s.length = 5)
    (g seen : ℕ) (hg : g < 256) (e : act g j = code s) (no : seen.testBit j = false)
    (h : visit (transitions (8+d)) (marked (code t) (code z) d) v (code w) g seen = true) :
    Along (fun u => Path d u (t ++ z)) v (w ++ s) := by
  induction v generalizing w s g seen with
  | nil =>
    rw [visit,beq_iff_eq] at h
    have f := all_set hj
    rw [← h,Nat.testBit_or,no,Bool.false_or,pull_ok hg hj,e] at f
    exact marked_ok ht hz d w s hw hs f
  | cons c cs ih =>
    let m := seen ||| pull g (get (marked (code t) (code z) d) (code w))
    rw [Along]
    cases he : m.testBit j with
    | true =>
      unfold m at he
      rw [Nat.testBit_or,no,Bool.false_or,pull_ok hg hj,e] at he
      exact .inl (marked_ok ht hz d w s hw hs he)
    | false =>
      have ne : ¬ ((m == full) = true) := by
        intro b
        have f := beq_iff_eq.mp b
        exact Bool.false_ne_true (he.symm.trans ((congrArg (fun x : ℕ => x.testBit j) f).trans (all_set hj)))
      have a : get (transitions (8+d)) (2*code w+c.toNat) = edge w c := by
        rw [edge,hw]
      obtain ⟨u,r,l,f,p,x,y⟩ := edge_ok w c s hs
      rw [p]
      rw [visit] at h
      unfold m at ne
      simp only [ite_eq_right ne,a,x] at h
      exact .inr (ih u r (l.trans hw) f (mul g (perm (edge w c))) m (mul_lt hg (perm_lt _))
        (by rw [apply_mul hg (perm_lt _) hj,e,y]) he h)

lemma chunk_ok {t z : Word} (ht : t.length = 8) (hz : z.length = 5)
    (d p start len : ℕ) (h : chunk (code t) (code z) d p start len = true)
    (w s : Word) (hw : w.length = 8+d) (hs : s.length = 5)
    (lo : start ≤ code w) (hi : code w < start+len) :
    Path (d+p) (ones p ++ (w ++ s)) (t ++ z) := by
  rw [chunk,Array.all_eq_true] at h
  have a := h (code w-start) (by rw [Array.size_ofFn]; omega)
  rw [Array.getElem_ofFn,id_eq,Nat.add_sub_of_le lo] at a
  have q := visit_ok ht hz d _ _ (small hs) w s hw hs 0 0 (by decide)
    (tests.1 _ (small hs)).1 (by simp) a
  have b := row_ok (t ++ z) d (ones p) (w ++ s) q
  rwa [show (ones p).length = p by simp [ones]] at b

#print axioms chunk_ok
end Kol.Columns.Packed
