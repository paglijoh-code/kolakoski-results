import ColMaps
namespace Kol.Columns.Packed
open Kol.Seeds

lemma flip_len (w : Word) : (flip w).length = w.length := by simp [Seeds.flip]

lemma sumFlip (w : Word) : code (flip w) + code w + 1 = 2^w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change code ((!b)::flip w) + code (b::w) + 1 = _
    rw [List.length_cons,pow_succ,code,code]
    cases b <;> simp <;> omega

lemma reflect (c : Bool) (s : Word) : Bf [c] (flip (Bf [c] s)) = flip s := by
  generalize h : s.length = n
  induction n generalizing s c with
  | zero => simp at h; subst s; rfl
  | succ n ih =>
    cases s with
    | nil => simp at h
    | cons b s =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      have f (x : Bool) (w : Word) : flip (x::w) = (!x)::flip w := rfl
      have a := ih b s h
      have d := ih b (Bf [b] s) (by rw [Bf_length,h])
      cases c <;> simp only [crossOne,f,Bool.not_not,Bool.false_eq_true,ite_false,ite_true,d,a]

lemma invert (c : Bool) (s : Word) : Binvf [c] (flip s) = flip (Bf [c] s) := by
  exact (congrArg (Binvf [c]) (reflect c s)).symm.trans (Binvf_Bf _ _)

lemma flipEdge (b : Bool) (w : Word) :
    get (transitions w.length) (2*2^w.length-1-code (b::w)) = edge (flip w) (!b) := by
  have := sumFlip w
  rw [edge,flip_len,code]
  congr 1
  cases b <;> simp <;> omega

lemma backHit (b : Bool) (w s : Word) (hs : s.length = 5) (r : A)
    (p : let n := 2^w.length
         let v := get (transitions w.length) (2*n-1-code (b::w))
         (remap 2 (pull (perm v) (remap 2 (get r (n-1-dst v))))).testBit (code s) = true) :
    ∃ u v : Word, u.length = w.length ∧ v.length = 5 ∧
      Binvf [!b] (w ++ s) = u ++ v ∧ (get r (code u)).testBit (code v) = true := by
  have f : (flip s).length = 5 := by rw [flip_len,hs]
  obtain ⟨u,v,l,m,e,x,y⟩ := edge_ok (flip w) (!b) (flip s) f
  rw [flip_len] at l
  have h : 31-code s = code (flip s) := by have z := sumFlip s; rw [hs] at z; omega
  have j : 31-code v = code (flip v) := by have z := sumFlip v; rw [m] at z; omega
  have k : 2^w.length-1-code u = code (flip u) := by have z := sumFlip u; rw [l] at z; omega
  simp only [flipEdge,x,k,flipMask (small hs),h,pull_ok (perm_lt _) (small f),y,
    flipMask (small m),j] at p
  refine ⟨flip u,flip v,by rw [flip_len,l],by rw [flip_len,m],?_,p⟩
  have t := invert (!b) (flip w ++ flip s)
  rw [e] at t
  simpa [Seeds.flip,List.map_map,Function.comp_def] using t

#print axioms backHit
end Kol.Columns.Packed
