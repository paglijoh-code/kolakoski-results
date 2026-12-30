import LastBit
import ColDone

/-! results/returns/last-crossing: the crossing index is at least twelve. -/
namespace Kol.Cross
open Kol.Pairs

/-- The first thirteen bits at cut 3 occur at arbitrarily late cuts. -/
theorem thirteen : Far 13 3 3 := by
  intro M
  obtain ⟨y,l,_,p⟩ := Kol.Columns.appendixGaps.1.1 M
  exact ⟨y,l,by rw [Nat.sub_self,Nat.add_zero,seg_self,seg_self],p⟩

theorem Crossing.twelve {i x y : ℕ} (h : Crossing i x y) : 12 ≤ i := by
  have := (h.three 13).mp thirteen
  omega

/-- The first twelve bits at cut 5 occur at arbitrarily late cuts. -/
theorem twelve_five : Far 12 5 5 := by
  intro M
  obtain ⟨y,l,p⟩ := thirteen M
  have b := p.bits
  rw [phs_succ,phs_succ] at b
  exact ⟨P y,l.trans (le_P y),at_cut.mpr (List.cons.inj b).2⟩

/-- The number h of the last section is at least twelve. -/
theorem depth_twelve {n : ℕ} (d : Depth (n+1) 5 5) : 12 ≤ n := by
  have := (d 12).mp twelve_five
  omega

#print axioms Crossing.twelve
#print axioms depth_twelve
end Kol.Cross
