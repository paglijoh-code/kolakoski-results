import ColRow
import ColCover

namespace Kol.Columns

/-- Some visited cut satisfies Q. The empty row has a single cut. -/
def Along (Q : Word → Prop) : Word → Word → Prop
  | [], w => Q w
  | c::cs, w => Q w ∨ Along Q cs (Bf [c] w)

lemma startAlong {Q : Word → Prop} {w : Word} (e : Q w) (v : Word) : Along Q v w := by
  cases v with
  | nil => exact e
  | cons c cs => exact Or.inl e

lemma crossOne (b c : Bool) (w : Word) :
    Bf [c] (b::w) = (!b)::(if c then Bf [b] (Bf [b] w) else Bf [b] w) := by
  have z : Bf [b,b] w = Bf [b] (Bf [b] w) := Bf_append [b] [b] w
  cases c <;> cases b <;> simp [E,val,z]

lemma foldBack (t : Word) (d : ℕ) (v : Word) (b : Bool) (w : Word)
    (h : Along (fun u => Path d u t) (stretchRow b v) w) :
    Along (fun u => Path (d+1) u t) v (b::w) := by
  induction v generalizing b w with
  | nil =>
    rw [stretchRow,Along,Along] at h
    exact (splitPath _ _ _ _).mpr h
  | cons c cs ih =>
    rw [Along,crossOne]
    cases c
    · change Along _ (b :: stretchRow (!b) cs) w at h
      rw [Along] at h
      exact h.imp (fun p => (splitPath _ _ _ _).mpr (.inl p)) (fun p => ih _ _ p)
    · change Along _ (b :: b :: stretchRow (!b) cs) w at h
      rw [Along,Along] at h
      rcases h with p|p|p
      · exact .inl ((splitPath _ _ _ _).mpr (.inl p))
      · exact .inl ((splitPath _ _ _ _).mpr (.inr p))
      · exact .inr (ih _ _ p)

lemma row_ok (t : Word) (d : ℕ) (p w : Word)
    (h : Along (fun u => Path d u t) (row p) w) :
    Path (d+p.length) (p ++ w) t := by
  induction p using List.reverseRecOn generalizing d w with
  | nil => exact h
  | append_singleton p b ih =>
    have r : row (p ++ [b]) = stretchRow b (row p) := by simp [row]
    rw [r] at h
    have a := ih (d+1) (b::w) (foldBack _ _ _ _ _ h)
    rw [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append,
      show d+(p.length+1) = d+1+p.length by omega]
    exact a

lemma scan_ok (t : Word) (d : ℕ) (v w : Word) (l : w.length = t.length+d)
    (p : scan (tableFor t d) (base t d) v (code w) = true) :
    Along (fun u => Path d u t) v w := by
  induction v generalizing w with
  | nil => exact (hits_ok t w d l).mp p
  | cons b v ih =>
    rw [scan,Bool.or_eq_true] at p
    rw [Along]
    rcases p with h|h
    · exact .inl ((hits_ok t w d l).mp h)
    · have a := tab_ok w b
      rw [l] at a
      rw [tableFor,a,Option.getD_some] at h
      exact .inr (ih _ (by rw [Bf_length,l]) h)

#print axioms row_ok
#print axioms scan_ok
end Kol.Columns
