import BreakRealize

/-! Finite breaks and transport of an oriented subinterval. -/
namespace Kol.Breaks
open Kol.Seeds Kol.ReturnPads Kol.FirstStart Kol.ReturnGaps

def target (s : Bool) (i : ℕ) := if s then Seeds.flip (phs i 3) else phs i 3
def Hit (s : Bool) (i y : ℕ) := phs i y = target s i
def Split (s : Bool) (i y : ℕ) := 3 < y ∧ Hit s i y ∧ ¬ Hit s (i+1) y
def Heights (s : Bool) (i : ℕ) := ∃ y, Split s i y

variable {s t : Bool} {i j n y a b u v x z : ℕ}

lemma hit_iff : Hit s i y ↔ Match s i 3 3 y y := by
  cases s <;> simp [Hit,target] <;> exact
    ⟨fun h => ⟨by simp [seg_self,orient],h⟩,fun h => h.hist⟩

lemma smaller (p : Hit s i y) (h : j ≤ i) : Hit s j y :=
  hit_iff.mpr (truncate (hit_iff.mp p) h)

lemma every (h : Universal) (s : Bool) (i N : ℕ) : ∃ y, N ≤ y ∧ Split s i y := by
  let b := target s (i+1)
  have len : b.length = i+1 := by cases s <;> simp [b,target,Seeds.flip,length_phs]
  let w := (b.take i) ++ [!(b[i]'(by omega))]
  have wl : w.length = i+1 := by simp [w,len]
  obtain ⟨y,ly,_,e⟩ := prescribe h w [] (by simpa [pre] using DB.smooth_pre 0) (N+4)
  rw [wl] at e
  refine ⟨y,by omega,by omega,?_,?_⟩
  · unfold Hit
    rw [← take_phs (Nat.le_succ i),e,List.take_append_of_le_length (by simp [len]),List.take_take,min_self]
    cases s <;> simp [b,target,Seeds.flip,← List.map_take,take_phs (Nat.le_succ i)]
  · intro g
    have eq : w = b := e.symm.trans g
    have q := congrArg (·[i]?) eq
    rw [show w = b.take i ++ [!(b[i]'(by omega))] from rfl,List.getElem?_append_right
      (by simp),show (b.take i).length = i by simp [len],Nat.sub_self,
      List.getElem?_eq_getElem (show i < b.length by omega)] at q
    simp at q

lemma lift_iff (hy : 3 < y) :
    Hit s (n+i) y ↔ Match s n (left^[i] 3) (right^[i] 3) (left^[i] y) (right^[i] y) := by
  induction i generalizing n with
  | zero => exact hit_iff
  | succ i ih =>
    have := grows (show 3 ≤ 3 by decide) i
    have := grows hy.le i
    simp only [Function.iterate_succ_apply']
    rw [show n+i.succ = n+1+i by omega,ih]
    exact ⟨fun p => p.pad (by omega) (iter_order le_rfl _) (by omega) (iter_order le_rfl _),
      fun p => recover p (by omega) (iter_order le_rfl _) (by omega) (iter_order le_rfl _)⟩

def mark (t : Bool) (x z : ℕ) := (if t then z else x).bodd ^^ t

lemma band (hy : 3 < y) (h : Hit s i y) :
    padWord y y i = orient s (padWord 3 3 i) ∧
    (Hit s (i+1) y ↔ mark s (left^[i] y) (right^[i] y) = (left^[i] 3).bodd) := by
  have w := many (hit_iff.mp h) (by decide) le_rfl hy.le le_rfl
  refine ⟨w,?_⟩
  rw [Nat.add_comm i 1,lift_iff hy]
  have p : seg (left^[i] y) (right^[i] y) = orient s (seg (left^[i] 3) (right^[i] 3)) := w
  cases s
  · exact ⟨fun q => by simpa [mark,phs] using q.hist,
      fun q => ⟨p,by simpa [mark,phs] using q⟩⟩
  · constructor
    · intro q
      have g := q.hist
      simp [phs,Seeds.flip] at g
      simp [mark,g]
    · intro q
      refine ⟨p,?_⟩
      simp [mark] at q
      simp [phs,Seeds.flip,q]

lemma piece {l m r : Word} (uv : u ≤ v) (e : seg u v = l ++ m ++ r) :
    u ≤ u+l.length ∧ u+l.length ≤ v-r.length ∧ v-r.length ≤ v ∧
      seg (u+l.length) (v-r.length) = m := by
  have z := congrArg List.length e
  simp only [length_seg,List.length_append] at z
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [show v-r.length = u+(l.length+m.length) by omega,
    Dek.seg_sub (T := v) (by omega) (by omega),e,List.append_assoc,List.drop_left,
    Nat.add_sub_cancel_left,List.take_left]

lemma shift_piece (eq : seg u v = orient s (seg a b)) (uv : u ≤ v)
    (ax : a ≤ x) (xz : x ≤ z) (zb : z ≤ b) :
    ∃ c d, u ≤ c ∧ c ≤ d ∧ d ≤ v ∧ seg c d = orient s (seg x z) ∧
      (if s then c+z = v+a ∧ d+x = v+a else c+a = u+x ∧ d+a = u+z) := by
  have len := congrArg List.length eq
  have dec : seg a b = seg a x ++ seg x z ++ seg z b := by
    rw [seg_append ax xz,seg_append (by omega) zb]
  rw [dec] at eq
  cases s
  · change seg u v = _ ++ _ ++ _ at eq
    obtain ⟨l,o,r,e⟩ := piece uv eq
    simp only [orient,Bool.false_eq_true,ite_false,length_seg] at len
    exact ⟨_,_,l,o,r,e,by simp only [Bool.false_eq_true,ite_false,length_seg]; omega⟩
  · simp only [orient,ite_true,List.reverse_append,← List.append_assoc] at eq
    obtain ⟨l,o,r,e⟩ := piece uv eq
    simp only [orient,ite_true,List.length_reverse,length_seg] at len
    exact ⟨_,_,l,o,r,e,by simp only [ite_true,List.length_reverse,length_seg]; omega⟩

#print axioms every
#print axioms band
end Kol.Breaks
