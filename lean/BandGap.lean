import FirstDiff
import NearSteps

/-! band-gap-scales. -/
namespace Kol.Band
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.Ages Kol.EndsTest
open Kol.RO Kol.FC Kol.MR Kol.Pairs Kol.Near
variable {a b c d u v x y z r s t m n h j N M : ℕ}

/-- The band W_s has the cuts [La s, Rb s]. -/
def La (s : ℕ) := left^[s] 3
def Rb (s : ℕ) := right^[s] 3
def wid (s : ℕ) := Rb s-La s
/-- A start of the ordinary word W_s in K. -/
def Start (s u : ℕ) := seg u (u+wid s) = seg (La s) (Rb s)
/-- Consecutive starts. -/
structure Cons (s u v : ℕ) : Prop where
  lt : u < v
  one : Start s u
  two : Start s v
  gap : ∀ w, u < w → w < v → ¬ Start s w
/-- The distance d belongs to G_s. -/
def G (s d : ℕ) := ∃ u, Cons s u (u+d) ∧
  ∀ N, ∃ c ≥ N, seg c (c+(d+wid s)) = seg u (u+(d+wid s))
/-- Bounded distances between consecutive starts. -/
def Bounded (s : ℕ) := ∃ M, ∀ u v, Cons s u v → v-u ≤ M
/-- K has finitely many histories. -/
def FiniteHistories := (Set.range fun x : ℕ => fun n => phs n x).Finite

lemma LaRb (s : ℕ) : La s ≤ Rb s := pads_le le_rfl s
lemma La_ge (s : ℕ) : 3+s ≤ La s := left_iter_ge le_rfl s
lemma La_add (s t : ℕ) : left^[s] (La t) = La (s+t) := (Function.iterate_add_apply left s t 3).symm
lemma Rb_add (s t : ℕ) : right^[s] (Rb t) = Rb (s+t) := (Function.iterate_add_apply right s t 3).symm

lemma La_lt (s : ℕ) : La s < La (s+1) := by
  rw [← La_add s 1]
  exact left_iter_mono le_rfl (by decide) s

lemma Rb_lt (s : ℕ) : Rb s < Rb (s+1) := by
  rw [Rb,Rb,Function.iterate_succ_apply']
  have := le_P (right^[s] 3)
  unfold right at *
  omega

lemma La_mono : StrictMono La := strictMono_nat_of_lt_succ La_lt

/-- B_j ≥ A_{j+2} for j ≥ 1. -/
lemma ahead (hj : 1 ≤ j) : La (j+2) ≤ Rb j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [← Rb_add i 1,show i+1+2 = i+3 by omega,← La_add i 3]
  exact pads_le (by decide) i

lemma start_at : Start s u ↔ At 0 (La s) (Rb s) u := ⟨fun h => ⟨h,rfl⟩,fun h => h.word⟩

/-- Exact padding. -/
lemma full_pad (ha : 3 ≤ a) (ab : a ≤ b) (hc : 3 ≤ c) (h : Full a b c) (t : ℕ) :
    Full (left^[t] a) (right^[t] b) (left^[t] c) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro q
    simp only [Function.iterate_succ_apply']
    exact pad_at (by have := left_iter_ge ha t; omega) (pads_le ab t)
      (by have := left_iter_ge hc t; omega) (ih (q+1))

lemma full_three : Full 3 3 z ↔ EqCol z 3 :=
  ⟨fun h r => (h r).bits,fun h r => ⟨by simp [seg_self],h r⟩⟩

/-- An exact later match of cut 3 gives an exact copy of the band. -/
lemma copy_band (hz : 3 ≤ z) (h : EqCol z 3) (s : ℕ) : Full (La s) (Rb s) (left^[s] z) :=
  full_pad le_rfl le_rfl hz (full_three.2 h) s

/-- The copy ends at the padded image of z. -/
lemma copy_end (hz : 3 ≤ z) (h : EqCol z 3) (s : ℕ) : left^[s] z+wid s = right^[s] z := by
  induction s with
  | zero => simp [wid,La,Rb]
  | succ s ih =>
    have A := (copy_band hz h s 1)
    have e := P_eq_add (show left^[s] z ≤ left^[s] z+wid s by omega)
    have f := P_eq_add (LaRb s)
    have w := A.word
    change seg (left^[s] z) (left^[s] z+wid s) = seg (La s) (Rb s) at w
    rw [w,ih] at e
    have p1 := left_iter_ge hz s
    have p2 := La_ge s
    have q1 := le_P (left^[s] z)
    have q2 := le_P (La s)
    have a1 : left^[s+1] z = P (left^[s] z)-1 := Function.iterate_succ_apply' _ _ _
    have a2 : right^[s+1] z = P (right^[s] z)+1 := Function.iterate_succ_apply' _ _ _
    have a3 : La (s+1) = P (La s)-1 := Function.iterate_succ_apply' _ _ _
    have a4 : Rb (s+1) = P (Rb s)+1 := Function.iterate_succ_apply' _ _ _
    have a5 : wid (s+1) = Rb (s+1)-La (s+1) := rfl
    omega

/-! Recurrence. -/
section late
variable (Y : ∃ y, 3 < y ∧ EqCol y 3)
include Y

/-- W_s recurs arbitrarily late, with its whole history. -/
theorem band_recurs (s N : ℕ) : ∃ c ≥ N, Full (La s) (Rb s) c := by
  obtain ⟨z,hz,e⟩ := many_hits Y (N+3)
  exact ⟨left^[s] z,by have := left_iter_ge (show 3 ≤ z by omega) s; omega,copy_band (by omega) e s⟩

/-- A marked cut shared by the bands k and k+1. -/
def Two (k : ℕ) := ∃ z, EqCol z 3 ∧ La (k+1) ≤ z ∧ z ≤ Rb k

omit Y in
lemma Two.pos (h : Two m) : 1 ≤ m := by
  obtain ⟨z,-,a,b⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | q
  · have : La (0+1) = 4 := by decide
    have : Rb 0 = 3 := rfl
    omega
  · exact q

lemma some_two : ∃ k, Two k := by
  obtain ⟨z,hz,e⟩ := many_hits Y (La 2)
  have ex : ∃ i, z < La i := ⟨z,by have := La_ge z; omega⟩
  have a := Nat.find_spec ex
  have b := Nat.find_min ex (m := Nat.find ex-1)
  generalize Nat.find ex = i at a b
  have i3 : 3 ≤ i := by
    by_contra! q
    have := La_mono.monotone (show i ≤ 2 by omega); omega
  have := ahead (j := i-2) (by omega)
  refine ⟨i-2,z,e,?_,?_⟩
  · rw [show i-2+1 = i-1 by omega]; have := b (by omega); omega
  · rw [show i-2+2 = i by omega] at this; omega
omit Y

/-- Occupied ages add. -/
lemma Two.add (h : Two m) (hx : EqCol x 3) (lo : La n ≤ x) (hi : x ≤ Rb n) : Two (m+n) := by
  obtain ⟨z,e,a,b⟩ := h
  have hz : 3 ≤ z := by have := La_ge (m+1); omega
  have F := copy_band hz e n
  have E := copy_end hz e n
  refine ⟨left^[n] z+(x-La n),fun r => ((F r).sub lo le_rfl hi).bits.trans (hx r),?_,?_⟩
  · have : left^[n] (La (m+1)) ≤ left^[n] z := by
      rcases a.eq_or_lt with q | q
      · rw [q]
      · exact (left_iter_mono (by have := La_ge (m+1); omega) q n).le
    rw [La_add,show n+(m+1) = m+n+1 by omega] at this
    omega
  · have : right^[n] z ≤ right^[n] (Rb m) := right_mono b n
    rw [Rb_add,Nat.add_comm n m] at this
    unfold wid at E; omega

lemma Two.all (h : Two m) : ∃ M, ∀ n ≥ M, Two n := by
  have hm := h.pos
  have step (p : ℕ) (q : Two p) : Two (p+m) ∧ Two (p+(m+1)) := by
    obtain ⟨z,e,a,b⟩ := h
    have := La_lt m
    exact ⟨q.add e (by omega) b,q.add e a (b.trans (Rb_lt m).le)⟩
  have g (i : ℕ) : ∀ l, Two (m+i*m+l*(m+1)) := by
    intro l
    induction l with
    | zero =>
      induction i with
      | zero => simpa using h
      | succ i ih => have := (step _ ih).1; convert this using 1; ring
    | succ l ih => have := (step _ ih).2; convert this using 1; ring
  refine ⟨m+m*m,fun n hn => ?_⟩
  have a := Nat.div_add_mod (n-m) m
  have b := Nat.mod_lt (n-m) (show m > 0 by omega)
  have c : m ≤ (n-m)/m := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have := g ((n-m)/m-(n-m)%m) ((n-m)%m)
  convert this using 1
  rw [Nat.sub_mul]
  have : (n-m)%m*m ≤ (n-m)/m*m := Nat.mul_le_mul_right m (by omega)
  rw [Nat.mul_add,Nat.mul_one]
  rw [Nat.mul_comm m] at a
  omega

end late

lemma lm : Monotone left := fun a b h => by
  have := P_mono h
  show P a-1 ≤ P b-1
  omega

/-! Late returns recur. -/
lemma strip (hu : La n ≤ u) : ∃ j ≥ n, La j ≤ u ∧ u < La (j+1) := by
  have ex : ∃ i, u < La i := ⟨u,by have := La_ge u; omega⟩
  have a := Nat.find_spec ex
  have b := Nat.find_min ex (m := Nat.find ex-1)
  generalize Nat.find ex = i at a b
  have i0 : n < i := by
    by_contra! q
    have := La_mono.monotone q; omega
  refine ⟨i-1,by omega,by have := b (by omega); omega,?_⟩
  rwa [show i-1+1 = i by omega]

/-- For large j the bands j and j+1 share a copy of W_s. -/
lemma shared (Y : ∃ y, 3 < y ∧ EqCol y 3) (s : ℕ) :
    ∃ J, ∀ j ≥ J, ∃ q, Start s q ∧ La (j+1) ≤ q ∧ q+wid s ≤ Rb j := by
  obtain ⟨k,hk⟩ := some_two Y
  obtain ⟨M,hM⟩ := hk.all
  refine ⟨M+s,fun j hj => ?_⟩
  obtain ⟨z,e,a,b⟩ := hM (j-s) (by omega)
  have hz : 3 ≤ z := by have := La_ge (j-s+1); omega
  refine ⟨left^[s] z,(copy_band hz e s 0).word,?_,?_⟩
  · have := lm.iterate s a
    rwa [La_add,show s+(j-s+1) = j+1 by omega] at this
  · have := right_mono b s
    rwa [Rb_add,show s+(j-s) = j by omega,← copy_end hz e s] at this

/-- All but finitely many distances between consecutive starts belong to G_s. -/
theorem late_recur (Y : ∃ y, 3 < y ∧ EqCol y 3) (s : ℕ) :
    ∃ N, ∀ u v, N ≤ u → Cons s u v → G s (v-u) := by
  obtain ⟨J,hJ⟩ := shared Y s
  refine ⟨La J,fun u v hu C => ?_⟩
  obtain ⟨j,hj,a,b⟩ := strip hu
  obtain ⟨q,Q,c,d⟩ := hJ j hj
  have vq : v ≤ q := by
    by_contra! l
    exact C.gap q (by omega) l Q
  have lt := C.lt
  refine ⟨u,by rwa [Nat.add_sub_of_le lt.le],fun N => ?_⟩
  obtain ⟨c,hc,F⟩ := band_recurs Y j N
  have := ((F 0).sub (x := u) (z := v+wid s) a (by omega) (by omega)).word
  refine ⟨c+(u-La j),by omega,?_⟩
  rw [show u+(v-u+wid s) = v+wid s by omega]
  rwa [show v+wid s-u = v-u+wid s by omega] at this

/-- The word from the first start to the end of the second determines that they are consecutive. -/
lemma copy_cons (h : Cons s u (u+d)) (e : seg c (c+(d+wid s)) = seg u (u+(d+wid s))) :
    Cons s c (c+d) := by
  have A : At 0 u (u+(d+wid s)) c := ⟨by rwa [Nat.add_sub_cancel_left],rfl⟩
  have t (i : ℕ) (hi : i ≤ d) : Start s (c+i) ↔ Start s (u+i) := by
    have := (A.sub (x := u+i) (z := u+i+wid s) (by omega) (by omega) (by omega)).word
    rw [show u+i-u = i by omega,show u+i+wid s-(u+i) = wid s by omega] at this
    rw [Start,this,Start]
  have lt := h.lt
  refine ⟨by omega,by simpa using (t 0 (by omega)).2 h.one,(t d le_rfl).2 h.two,fun w a b q => ?_⟩
  refine h.gap (u+(w-c)) (by omega) (by omega) ((t (w-c) (by omega)).1 ?_)
  rwa [Nat.add_sub_of_le a.le]

#print axioms band_recurs
#print axioms late_recur
end Kol.Band
