import ColWalk
namespace Kol.Columns

def wing (c : Bool) : ℕ → Word
  | 0 => []
  | n+1 => let w := wing c n
           E c w ++ [c ^^ w.length.bodd]

def seedWord (n : ℕ) := (wing false n).reverse ++ wing true n

lemma sizes :
    (wing false 12).length = 226 ∧ (wing true 12).length = 339 ∧
    (wing false 14).length = 511 ∧ (wing true 14).length = 767 := by
  set_option maxRecDepth 16000 in
    decide +kernel

variable {a h u v x : ℕ}

lemma leftWing (l : 1 ≤ u) (m : u ≤ x) (o : x.bodd = true)
    (n : ℕ) (e : seg u x = (wing false n).reverse) :
    seg (P u-1) (P x) = (wing false (n+1)).reverse := by
  have k : u.bodd = (!(wing false n).length.bodd) := by
    have f := congrArg List.length e
    rw [length_seg,List.length_reverse] at f
    have g := bodd_sub m
    rw [f,o] at g
    revert g
    cases u.bodd <;> cases (wing false n).length.bodd <;> decide
  have b := l.trans (le_P u)
  rw [seg_cons (show P u-1 < P x by have := P_mono m; omega),Nat.sub_add_cancel b,
      SQ.k_pred_P l,← E_seg m,e,k,wing,List.reverse_append,E_reverse]
  simp

lemma rightWing (m : x ≤ v) (o : x.bodd = true) (n : ℕ) (e : seg x v = wing true n) :
    seg (P x) (P v+1) = wing true (n+1) := by
  have f := congrArg List.length e
  rw [length_seg] at f
  have g := bodd_sub m
  rw [o,f] at g
  rw [seg_snoc (P_mono m),k_P,← E_seg m,o,e,wing,g]

lemma pad (n r : ℕ) (s : Inside a h u v) (l : u ≤ x) (m : x ≤ v)
    (p : phs r x = ones r) (e : seg u x = (wing false n).reverse)
    (f : seg x v = wing true n) :
    ∃ i j, Inside a (h+r) i j ∧ seg i j = seedWord (n+r) := by
  induction r generalizing h u x v n with
  | zero =>
    exact ⟨u,v,s,by rw [← seg_append l m,e,f]; rfl⟩
  | succ r ih =>
    simp only [phs_succ,ones,List.replicate_succ,List.cons.injEq] at p
    have lu : 1 ≤ u := by have := s.lo; omega
    have i := ih (n+1) s.pad (show P u-1 ≤ P x by have := P_mono l; omega)
      (show P x ≤ P v+1 by have := P_mono m; omega) p.2
      (leftWing lu l p.1 n e) (rightWing m p.1 n f)
    rwa [show h+1+r = h+(r+1) by omega,show n+1+r = n+(r+1) by omega] at i

lemma makeSeed (n : ℕ) (s : Inside a h x x) (p : phs n x = ones n) :
    ∃ i j, Inside a (h+n) i j ∧ seg i j = seedWord n := by
  simpa using pad 0 n s le_rfl le_rfl p (by rw [seg_self]; rfl) (by rw [seg_self]; rfl)

#print axioms sizes
#print axioms makeSeed
end Kol.Columns
