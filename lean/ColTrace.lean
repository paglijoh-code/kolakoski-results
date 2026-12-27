import ColStops
namespace Kol.Columns.Packed

abbrev marks (t z : Word) (d : ℕ) := flexible t.length (code t) (code z) d

lemma trace_ok (t z : Word) (hz : z.length = 5) (d : ℕ)
    (v : Word) (j : ℕ) (hj : j < 32) (w s : Word) (hw : w.length = t.length+d)
    (hs : s.length = 5) (g seen : ℕ) (hg : g < 256) (e : act g j = code s)
    (no : seen.testBit j = false)
    (h : (traceRow (transitions (t.length+d)) (marks t z d) v (code w) g seen).testBit j = true) :
    walk (t ++ z) d v (w ++ s) = true := by
  induction v generalizing w s g seen with
  | nil =>
    rw [traceRow,Nat.testBit_or,no,Bool.false_or,pull_ok hg hj,e] at h
    exact flexible_ok _ _ hz d w s hw hs h
  | cons c cs ih =>
    let m := seen ||| pull g (get (marks t z d) (code w))
    rw [walk,Bool.or_eq_true]
    cases he : m.testBit j with
    | true =>
      unfold m at he
      rw [Nat.testBit_or,no,Bool.false_or,pull_ok hg hj,e] at he
      exact .inl (flexible_ok _ _ hz d w s hw hs he)
    | false =>
      have ne : ¬ ((m == full) = true) := by
        intro b
        have f := beq_iff_eq.mp b
        exact Bool.false_ne_true (he.symm.trans ((congrArg (fun x : ℕ => x.testBit j) f).trans (all_set hj)))
      have a : get (transitions (t.length+d)) (2*code w+c.toNat) = edge w c := by rw [edge,hw]
      obtain ⟨u,r,l,f,p,x,y⟩ := edge_ok w c s hs
      rw [p]
      rw [traceRow] at h
      unfold m at ne
      simp only [ite_eq_right ne,a,x] at h
      exact .inr (ih u r (l.trans hw) f (mul g (perm (edge w c))) m (mul_lt hg (perm_lt _))
        (by rw [apply_mul hg (perm_lt _) hj,e,y]) he h)

lemma traced (t z : Word) (hz : z.length = 5) (d : ℕ)
    (v w s : Word) (hw : w.length = t.length+d) (hs : s.length = 5)
    (h : (traceRow (transitions (t.length+d)) (marks t z d) v (code w) 0 0).testBit (code s) = true) :
    walk (t ++ z) d v (w ++ s) = true :=
  trace_ok _ _ hz d v _ (small hs) w s hw hs 0 0 (by decide) (tests.1 _ (small hs)).1 (by simp) h

#print axioms traced
end Kol.Columns.Packed
