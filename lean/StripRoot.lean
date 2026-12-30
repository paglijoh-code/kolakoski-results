import StripTests
import OneDefect
import GapChain
import RowCounts

/-! ordinary-strip-tests: a root against its next padded image, and the rates at which a gap
opens (results/returns/ordinary-strip-tests, root-test). -/
namespace Kol.StripTest
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds Kol.EndsTest
open Kol.Pairs Kol.One
variable {a b c d p q u v w x y z r t n m N L j i M C : ℕ}

lemma left_eq (x : ℕ) : left x = P x-1 := rfl
lemma right_eq (x : ℕ) : right x = P x+1 := rfl

/-- A gap of width 8+w has width at least 8+(4/3)^i w after i steps. -/
lemma rate (h : x+8+w ≤ y) (i : ℕ) :
    ∃ w', right^[i] x+8+w' ≤ left^[i] y ∧ 4^i*w ≤ 3^i*w' := by
  induction i with
  | zero => exact ⟨w,h,le_rfl⟩
  | succ i ih =>
    obtain ⟨w',g,e⟩ := ih
    have := P_growth (show right^[i] x ≤ left^[i] y by omega)
    have := P_mono (show right^[i] x ≤ left^[i] y by omega)
    refine ⟨P (left^[i] y)-P (right^[i] x)-10,?_,?_⟩
    · rw [Function.iterate_succ_apply',Function.iterate_succ_apply',left_eq,right_eq]
      omega
    · have l : 4*w' ≤ 3*(P (left^[i] y)-P (right^[i] x)-10) := by omega
      calc 4^(i+1)*w = 4*(4^i*w) := by ring
        _ ≤ 4*(3^i*w') := Nat.mul_le_mul_left _ e
        _ = 3^i*(4*w') := by ring
        _ ≤ 3^i*(3*(P (left^[i] y)-P (right^[i] x)-10)) := Nat.mul_le_mul_left _ l
        _ = _ := by ring

/-- A gap of width nine stays that wide. -/
lemma stay (h : right^[t] x+9 ≤ left^[t] y) (l : t ≤ j) : right^[j] x+9 ≤ left^[j] y := by
  obtain ⟨w',g,e⟩ := rate (w := 1) (show right^[t] x+8+1 ≤ left^[t] y by omega) (j-t)
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.sub_add_cancel l] at g
  have : 0 < w' := Nat.pos_of_ne_zero fun z => by
    rw [z] at e
    have : 0 < 4^(j-t) := by positivity
    omega
  omega

/-- A gap of width six reaches width nine. -/
lemma nine (h : right^[t] x+6 ≤ left^[t] y) : ∃ T, right^[T] x+9 ≤ left^[T] y := by
  by_contra! no
  have six (i : ℕ) : right^[t+i] x+6 ≤ left^[t+i] y := gone h (Nat.le_add_right t i)
  have step (i : ℕ) : seg (right^[t+i+1] x) (left^[t+i+1] y) =
      Gap.step (right^[t+i] x).bodd (seg (right^[t+i] x) (left^[t+i] y)) := by
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact gap_step (by have := six i; omega)
  have ok (i : ℕ) : Gap.ok (seg (right^[t+i] x) (left^[t+i] y)) = true := by
    have := ok_seg (left^[t+i] y-right^[t+i] x) (right^[t+i] x)
    rwa [Nat.add_sub_of_le (by have := six i; omega)] at this
  have three (i : ℕ) : left^[t+i] y-right^[t+i] x < left^[t+i+3] y-right^[t+i+3] x := by
    have s0 := six i
    have n0 := no (t+i)
    have s1 := step i
    have s2 := step (i+1)
    have s3 := step (i+2)
    have o1 := ok (i+1)
    have o2 := ok (i+2)
    have o3 := ok (i+3)
    rw [← Nat.add_assoc] at s2 s3 o1 o2 o3
    rw [show t+i+2+1 = t+i+3 by omega] at s3
    rw [show t+i+1+1 = t+i+2 by omega] at s2
    have g := (Gap.grow (c := (right^[t+i] x).bodd) (d := (right^[t+i+1] x).bodd)
      (e := (right^[t+i+2] x).bodd) (w := seg (right^[t+i] x) (left^[t+i] y))
      (by rw [length_seg]; omega) (by rw [length_seg]; omega) (ok i) (by rwa [← s1])
      (by rwa [← s1,← s2]) (by rwa [← s1,← s2,← s3])).2
    rwa [← s1,← s2,← s3,length_seg,length_seg] at g
  have a0 := three 0
  have a1 := three 3
  have a2 := three 6
  have a3 := six 0
  have a4 := no (t+9)
  rw [show t+3+3 = t+6 by omega] at a1
  rw [show t+6+3 = t+9 by omega] at a2
  rw [Nat.add_zero] at a0 a3
  omega

/-- A maximal supplied root outside the list of eight never meets its own padded image, and the
gap between them reaches width six. -/
theorem root_test (h : Mx Supply a b) (a6 : 6 ≤ a) (ba : b ≤ a+1) (no : (a,b) ∉ left8) :
    ∃ t, right^[t] b+6 ≤ left^[t] (left a) := by
  have ab := h.2.1
  rcases (show b = a ∨ b = a+1 by omega) with rfl | rfl
  · rcases Nat.lt_or_ge b 12 with s | s
    · interval_cases b
      · exact (no (by decide)).elim
      · exact (no (by decide)).elim
      · exact (no (by decide)).elim
      · exact (no (by decide)).elim
      · exact ⟨7,by decide +kernel⟩
      · exact ⟨4,by decide +kernel⟩
    · have := left_shift (by omega) s
      rw [show left 12 = 18 by decide +kernel] at this
      exact ⟨0,by simp only [Function.iterate_zero_apply]; omega⟩
  · rcases Nat.lt_or_ge a 15 with s | s
    · have e := single_sides h (by omega)
      interval_cases a
      · exact (e (by decide +kernel)).elim
      · exact (no (by decide)).elim
      · exact (no (by decide)).elim
      · exact (e (by decide +kernel)).elim
      · exact (no (by decide)).elim
      · exact (no (by decide)).elim
      · exact ⟨3,by decide +kernel⟩
      · exact ⟨1,by decide +kernel⟩
      · exact (e (by decide +kernel)).elim
    · have := left_shift (by omega) s
      rw [show left 15 = 22 by decide +kernel] at this
      exact ⟨0,by simp only [Function.iterate_zero_apply]; omega⟩

/-- The first contacts of the eight pairs, in the order of the list. -/
theorem contacts : ((left8.zip [2,3,1,3,2,11,3,4]).map fun ((a,b),t) =>
    (right^[t] b,left^[t] (left a))) = [(16,16),(28,28),(13,13),(33,33),(24,23),(994,994),
      (43,42),(72,71)] ∧ ((left8.zip [2,3,1,3,2,11,3,4]).all fun ((a,b),t) =>
      (List.range t).all fun i => decide (right^[i] b < left^[i] (left a))) = true := by
  decide +kernel

lemma meet (m : (a,b) ∈ left8) : ∃ i, left^[i] (left a) ≤ right^[i] b := by
  simp only [left8,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨2,by decide +kernel⟩
  · exact ⟨3,by decide +kernel⟩
  · exact ⟨1,by decide +kernel⟩
  · exact ⟨3,by decide +kernel⟩
  · exact ⟨2,by decide +kernel⟩
  · exact ⟨11,by decide +kernel⟩
  · exact ⟨3,by decide +kernel⟩
  · exact ⟨4,by decide +kernel⟩

/-- The gaps between a root and its image are bounded exactly for the eight pairs. -/
theorem root_bounded (h : Mx Supply a b) (a6 : 6 ≤ a) (ba : b ≤ a+1) :
    ((∃ C, ∀ i, left^[i] (left a) ≤ right^[i] b+C) ↔ (a,b) ∈ left8) ∧
    ((∃ i, left^[i] (left a) ≤ right^[i] b) ↔ (a,b) ∈ left8) := by
  constructor
  · constructor
    · rintro ⟨C,hC⟩
      by_contra no
      obtain ⟨t,g⟩ := root_test h a6 ba no
      obtain ⟨T,g⟩ := nine g
      obtain ⟨w',e,f⟩ := rate (w := 1) (show right^[T] b+8+1 ≤ left^[T] (left a) by omega) (4*C)
      rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at e
      have := hC (4*C+T)
      have big (C : ℕ) : 3^(4*C)*(C+1) ≤ 4^(4*C) := by
        induction C with
        | zero => decide
        | succ C ih =>
          calc 3^(4*(C+1))*(C+1+1) = 3^(4*C)*(81*(C+2)) := by ring
            _ ≤ 3^(4*C)*(256*(C+1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 256*(3^(4*C)*(C+1)) := by ring
            _ ≤ 256*4^(4*C) := Nat.mul_le_mul_left _ ih
            _ = _ := by ring
      have := big C
      have : 3^(4*C)*(C+1) ≤ 3^(4*C)*w' := by omega
      have := Nat.le_of_mul_le_mul_left this (by positivity)
      omega
    · intro m
      obtain ⟨t,g⟩ := meet m
      refine ⟨∑ i ∈ Finset.range (t+1),left^[i] (left a),fun i => ?_⟩
      rcases Nat.lt_or_ge i (t+1) with s | s
      · have := Finset.single_le_sum (f := fun i => left^[i] (left a))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr s)
        exact this.trans (Nat.le_add_left _ _)
      · have := surplus g (i-t)
        rw [Nat.add_sub_of_le (by omega)] at this
        omega
  · constructor
    · rintro ⟨i,g⟩
      by_contra no
      obtain ⟨t,e⟩ := root_test h a6 ba no
      have e' := gone e (Nat.le_add_right t i)
      have := surplus g t
      rw [Nat.add_comm i t] at this
      omega
    · exact fun m => meet m

/-- Every maximal supplied interval descends from a root. -/
theorem from_root (A : ¬ Supply 3 3) : ∀ a b, Mx Supply a b →
    ∃ j p q, Mx Supply p q ∧ q ≤ p+1 ∧ left^[j] p = a ∧ right^[j] q = b := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b h
  by_cases s : b ≤ a+1
  · exact ⟨0,a,b,h,s,rfl,rfl⟩
  obtain ⟨u,v,g,e,f⟩ := h.parent A sup_supply (by omega)
  have := left_grows (show 3 ≤ u by have := g.1; omega)
  obtain ⟨j,p,q,k,l,e',f'⟩ := ih u (by omega) v g
  exact ⟨j+1,p,q,k,l,by rw [Function.iterate_succ_apply',e',e],
    by rw [Function.iterate_succ_apply',f',f]⟩

/-- Without supply at cut 5 all maximal intervals start at 6 or later. -/
lemma root_six (F : ¬ Supply 5 5) (h : Mx Supply a b) : 6 ≤ a := by
  have a4 := h.1
  have ab := h.2.1
  by_contra! l
  rcases (show a = 4 ∨ a = 5 by omega) with rfl | rfl
  · have p := sup_supply.pad 4 b le_rfl ab h.2.2.1
    refine F (supply_sub p (by decide) le_rfl ?_)
    have := le_P b; rw [right_eq]; omega
  · exact F (supply_sub h.2.2.1 le_rfl le_rfl ab)

#print axioms root_test
#print axioms contacts
#print axioms root_bounded
#print axioms from_root
end Kol.StripTest
