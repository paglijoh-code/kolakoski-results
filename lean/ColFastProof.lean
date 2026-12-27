import ColFast
import ColMask

namespace Kol.Columns

lemma bitEntry {n i : ℕ} (f : Fin n → Bool) (l : i < n) :
    (Array.ofFn f)[i]? = some (f ⟨i,l⟩) := by
  rw [Array.getElem?_eq_getElem (by simpa using l),Array.getElem_ofFn]

lemma half (b : Bool) (w : Word) : code (b::w)/2 = code w := by
  cases b <;> simp [code]; omega

lemma hits_ok (t w : Word) (d : ℕ) (h : w.length = t.length+d) :
    ((hits t.length (code t) d)[code w]?.getD false) = true ↔ Path d w t := by
  have l := bound w
  rw [h] at l
  induction d generalizing w with
  | zero =>
    rw [hits,bitEntry _ l,Option.getD_some,beq_iff_eq]
    constructor
    · exact fun e => ⟨[],rfl,uniqueCode h e⟩
    · rintro ⟨r,hr,e⟩
      simp at hr
      subst r
      exact congrArg code (show w = t from e)
  | succ d ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons,← Nat.add_assoc,Nat.succ.injEq] at h
      have z := tab_ok w b
      rw [h] at z
      rw [hits,bitEntry _ l,Option.getD_some]
      simp only [half, Bool.or_eq_true,splitPath]
      rw [code,z,Option.getD_some]
      exact or_congr (ih w h (by rw [← h]; exact bound _))
        (ih _ (by rw [Bf_length,h]) (by simpa [Bf_length,h] using bound (Bf [b] w)))

lemma up_ok (n k : ℕ) (w : Word) (c : Bool) (h : w.length = n+k) :
    up (tab n) k (2*code w+c.toNat) = code (Bf [c] w) := by
  induction k generalizing w c with
  | zero =>
    rw [up,← show w.length = n from h,tab_ok,Option.getD_some]
  | succ k ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons,← Nat.add_assoc,Nat.succ.injEq] at h
      have j : (2*code (b::w)+c.toNat)/2 = code (b::w) := half c _
      have z : (2*code (b::w)+c.toNat)%2 = c.toNat := by cases c <;> simp
      have r : code (b::w)%2 = b.toNat := by cases b <;> simp [code]
      simp only [up,j,z,r]
      simp only [code,ih w b h,ih (Bf [b] w) b (by rw [Bf_length,h]),Bf_cons]
      have q : Bf [b,b] w = Bf [b] (Bf [b] w) := Bf_append [b] [b] w
      cases c <;> cases b <;> simp [E,val,q]

abbrev base (t : Word) (d : ℕ) := hits t.length (code t) d
abbrev tableFor (t : Word) (d : ℕ) := tab (t.length+d)

lemma find_ok (t w : Word) (d k : ℕ) (h : w.length = t.length+d+k) :
    findHit (tableFor t d) (base t d) k (code w) = true ↔ Path (d+k) w t := by
  induction k generalizing w with
  | zero => exact hits_ok t w d h
  | succ k ih =>
    cases w with
    | nil => simp at h
    | cons b w =>
      rw [List.length_cons,← Nat.add_assoc,Nat.succ.injEq] at h
      have z : up (tableFor t d) k (code (b::w)) = code (Bf [b] w) := up_ok _ _ _ _ h
      rw [findHit,half,z,Bool.or_eq_true,← Nat.add_assoc,splitPath]
      exact or_congr (ih _ h) (ih _ (by rw [Bf_length,h]))

#print axioms find_ok
end Kol.Columns
