import ColVarOK
import ColV14P0
import ColV14P1
namespace Kol.Columns.Packed

theorem cert14 : Fourteen := by
  have h : ∀ j < 2, stage 9 511 31 14 1 12 (j*4194304) 4194304 = true := by
    intro j hj
    interval_cases j
    · exact stage14p0
    · exact stage14p1
  have a := stage_ok ((ones 14).take 9) ((ones 14).drop 9) (by decide) 14 1 12
    4194304 2 (by decide) h
  rw [List.take_append_drop] at a
  exact a

#print axioms cert14
end Kol.Columns.Packed
