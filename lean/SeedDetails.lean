import SeedSurplus
import SeedDecode

/-! Recurrence implications and the hand calculations in the strip reduction. -/
namespace Kol.Seeds
open Kol.ReturnGaps Kol.ReturnPads Kol.FirstStart

def TailRec := ∀ a b, 2 ≤ a → a ≤ b → ∀ N, ∃ u v, N ≤ u ∧ u ≤ v ∧ seg u v = seg a b
def Universal := ∀ w, DB.Smooth w → RO.IsFactor w

theorem recurrence_test (h : TailRec) : AnySeed (Repeats false) := by
  left
  intro n
  let i := n+1
  have l := grows (by decide : 3 ≤ 9) i
  obtain ⟨u,v,late,uv,eq⟩ := h (left^[i] 9) (right^[i] 9) (by omega)
    (iter_order le_rfl _) (left^[i] 9 + 1)
  obtain ⟨x,_,e,_,p⟩ := word_converse (s := false) (m := n) (a := 9) (b := 9)
    eq (by decide) le_rfl uv
  have high : 9 < x := by
    by_contra! bad
    have q := lm.iterate i bad
    change left^[i] x = u at e
    rw [e] at q
    omega
  exact ⟨x,high,truncate p (by omega)⟩

/-- Theorem D from three-predecessors is an explicit input. -/
theorem zero_recurrence
    (D : TailRec ↔ Universal ∨ ∃ x, 2 < x ∧ ∀ n, phs n x = phs n 2)
    (hz : price = 0) : TailRec ↔ Universal := by
  rw [D,or_iff_left (no_two hz)]

def gaps : ℕ → ℕ → ℕ → List (ℕ × List ℕ)
  | 0,_,_ => []
  | n+1,a,b => (b,(seg b (left a)).map val) :: gaps n (left a) (right b)

set_option maxRecDepth 4000 in
theorem hand_rows :
    gaps 7 10 10 = [(10,[2,2,1,1]),(16,[1,2,2,1]),(25,[2,2,1,1]),(38,[2,1,1,2]),
      (58,[1,2,1,2]),(88,[2,2,1,2]),(133,[1,2,2,1,2])] ∧
    gaps 4 11 11 = [(11,[2,1,1,2,1]),(18,[2,1,2,1,1]),(28,[1,2,1,1,2]),(43,[2,2,1,2,1])] ∧
    gaps 3 12 13 = [(13,[1,2,1,1,2]),(21,[1,1,2,1,2]),(33,[1,2,2,1,2])] ∧
    gaps 1 13 14 = [(14,[2,1,1,2,2])] := by decide +kernel

def evenRuns (a n : ℕ) := ((List.range n).map fun i => val (k (a+2*i+1))).sum

set_option maxRecDepth 4000 in
theorem hand_counts :
    P 25 = 37 ∧ P 37 = 55 ∧ k 37 = true ∧ P 38 = 57 ∧ k 57 = false ∧ P 58 = 87 ∧
    evenRuns 0 5 = 8 ∧ evenRuns 10 5 = 7 ∧ evenRuns 20 5 = 8 ∧ evenRuns 30 4 = 6 ∧
    (pre 11).count true = 6 ∧ k 11 = true ∧ (pre 14).count true = 7 ∧ k 14 = true := by
  decide +kernel

theorem comparison (i : ℕ) :
    0 < left^[i+2] 10 - right^[i+1] 10 ∧
    left^[i+2] 10 - right^[i+1] 10 ≤ left^[i+1] 14 - right^[i] 15 := by
  have q := rows.1 (i+1)
  rw [← Function.iterate_succ_apply] at q
  constructor
  · exact Nat.sub_pos_of_lt q
  · rw [Function.iterate_succ_apply left (i+1),Function.iterate_succ_apply right i,
      show left 10 = 14 by decide,show right 10 = 16 by decide]
    exact Nat.sub_le_sub_left (rm.iterate i (by decide : 15 ≤ 16)) _

#print axioms recurrence_test
#print axioms zero_recurrence
#print axioms hand_rows
#print axioms hand_counts
end Kol.Seeds
