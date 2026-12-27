import ColExtra
namespace Kol.Columns.Packed

lemma stretch_eq (b : Bool) (w : Word) :
    stretchRow b w = E b w ++ [b ^^ w.length.bodd] := by
  induction w generalizing b with
  | nil => cases b <;> rfl
  | cons c w ih =>
    rw [stretchRow,ih,E,List.append_assoc,List.length_cons,Nat.bodd_succ]
    have a : ((!b) ^^ w.length.bodd) = (b ^^ (!w.length.bodd)) := by
      cases b <;> cases w.length.bodd <;> rfl
    rw [a]; rfl

lemma side_eq (b : Bool) (n : ℕ) : row (List.replicate n b) = wing b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',row,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change stretchRow b (row (List.replicate n b)) = _
    rw [ih,stretch_eq,wing]

lemma source_eq (n : ℕ) : source n = seedWord n := by rw [source,side_eq,side_eq,seedWord]

lemma stage_ok (t z : Word) (hz : z.length = 5) (d e p len partsN : ℕ)
    (width : 2^(t.length+d) = partsN*len)
    (h : ∀ j < partsN, stage t.length (code t) (code z) d e p (j*len) len = true) :
    Covers (t ++ z) d e (seedWord p) := by
  intro x l
  rw [List.length_append,hz] at l
  let w := x.take (t.length+d)
  let v := x.drop (t.length+d)
  let s := v.take 5
  let u := v.drop 5
  have hw : w.length = t.length+d := by unfold w; rw [List.length_take,l]; omega
  have hv : v.length = 5+e := by unfold v; rw [List.length_drop,l]; omega
  have hs : s.length = 5 := by simp [s,hv]
  have hu : u.length = e := by simp [u,hv]
  have b := bound w
  rw [hw,width] at b
  have lp : 0 < len := by by_contra! a; rw [show len = 0 by omega,Nat.mul_zero] at b; omega
  have g := h (code w / len) ((Nat.div_lt_iff_lt_mul lp).mpr b)
  rw [stage,Array.all_eq_true] at g
  have r := g (code w % len) (by rw [Array.size_ofFn]; exact Nat.mod_lt _ lp)
  rw [Array.getElem_ofFn,id_eq,Nat.mul_comm (code w / len),Nat.div_add_mod] at r
  have a := cover_ok t z hz d e _ w s u hw hs hu r
  rw [source_eq,List.append_assoc,show s ++ u = v from List.take_append_drop _ _,
    show w ++ v = x from List.take_append_drop _ _] at a
  exact a

#print axioms stage_ok
end Kol.Columns.Packed
