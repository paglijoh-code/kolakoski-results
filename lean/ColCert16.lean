import ColVarOK
import ColV16P0
import ColV16P1
import ColV16P2
import ColV16P3
import ColV16P4
import ColV16P5
import ColV16P6
import ColV16P7
namespace Kol.Columns.Packed

theorem cert16 : Sixteen := by
  have h : ∀ j < 8, stage 11 1748 14 13 2 14 (j*2097152) 2097152 = true := by
    intro j hj
    interval_cases j
    · exact stage16p0
    · exact stage16p1
    · exact stage16p2
    · exact stage16p3
    · exact stage16p4
    · exact stage16p5
    · exact stage16p6
    · exact stage16p7
  have a := stage_ok ((bits4).take 11) ((bits4).drop 11) (by decide) 13 2 14
    2097152 8 (by decide) h
  rw [List.take_append_drop] at a
  exact a

#print axioms cert16
end Kol.Columns.Packed
