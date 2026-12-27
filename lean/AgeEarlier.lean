import AgeRuns

/-! Earlier-cut test. The two equivalences give the exact first disagreement too. -/
namespace Kol.Ages
open Kol.ReturnPads Kol.ReturnGaps Kol.FirstStart Kol.Seeds
variable {a b d e i j n m x y z : ℕ}

def NearImage (a y z : ℕ) :=
    z ≤ P y+10 ∧ P y ≤ z+10 ∧ phs 14 z = phs 14 a

theorem earlier (ha : 4 ≤ a) (hb : a ≤ 11) (ay : a < y)
    (p : phs 15 y = phs 15 a) (q : NearImage a y z) :
    z < P y ∧ P y-z = P a-a ∧ seg z (P y) = seg a (P a) ∧
    k (y-1) = k (a-1) ∧
    (∀ n, phs n (y-1) = phs n (a-1) ↔ phs n y = phs n a) ∧
    (∀ n, phs n z = phs n a ↔ phs (n+1) y = phs (n+1) a) := by
  have mem : (a,P a) ∈ Bridge.images := by
    refine List.mem_map.mpr ⟨a-4,List.mem_range.mpr (by omega),?_⟩
    simp [Nat.sub_add_cancel ha]
  have sep : a+2 ≤ P a := by have := left_grows (show 3 ≤ a by omega); unfold left at this; omega
  have t := Bridge.third_grid (i := a) (j := P a) (List.mem_append_left _ mem)
  have s := Bridge.third_grid (i := P a) (j := a)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(a,P a),mem,rfl⟩))
  change phs (14+1) y = phs (14+1) a at p
  rw [phs_succ 14 y,phs_succ 14 a,List.cons.injEq] at p
  obtain ⟨l,r,h⟩ := q
  obtain ⟨eq,w,fwd⟩ := Bridge.aligned (by omega) t s h p.2 l r
  have lt := RO.P_lt_iff.mpr ay
  let d := z-a
  have az : a+d = z := by unfold d; omega
  have endeq : P a+d = P y := by omega
  have u : Shift 14 a (P a) d := ⟨by omega,by rw [az,endeq,w],by rw [az,h]⟩
  have aux (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 2) : k (P y-i) = k (P a-i) := by
    rw [show P y-i = P a-i+d by omega,← u.letter (by omega) (by omega)]
  have letter : k (y-1) = k (a-1) := by
    rw [Bool.eq_iff_iff,prev_double y (by omega),prev_double a (by omega),
      aux 1 (by decide) (by decide),aux 2 (by decide) (by decide)]
  refine ⟨by omega,by omega,w,letter,fun n => ?_,fun n => ?_⟩
  · have e := Dek.phs_step_iff (m := n) letter
    rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at e
    exact e.symm
  · rw [fwd n,phs_succ,phs_succ,List.cons.injEq,p.1]
    simp

theorem excluded (ha : 4 ≤ a) (hb : a ≤ 11) (bad : ¬ Supply (a-1) (a-1)) :
    ∃ N, ∀ n ≥ N, ∀ y > a, phs n y = phs n a → ∀ z, ¬ NearImage a y z := by
  unfold Supply at bad
  push Not at bad
  obtain ⟨m,h⟩ := bad
  refine ⟨max m 15,?_⟩
  intro n hn y ay p z q
  have t := earlier ha hb ay (truncBits (by omega) p) q
  have e := (t.2.2.2.2.1 m).mpr (truncBits (by omega) p)
  exact h ⟨y-a,by omega,by simp [seg_self],by rw [show a-1+(y-a) = y-1 by omega,e]⟩

#print axioms earlier
#print axioms excluded
end Kol.Ages
