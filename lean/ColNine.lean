import ColCover
import ColFastRun

namespace Kol.Columns

theorem nine : Transfer [] 31 22 (ones 9) :=
  verify_ok (ones 9) 16 6 nineChecked

theorem seedFromNine (b : Transfer (ones 9) 27 25 (ones 11))
    (c : Transfer (ones 11) 27 26 (ones 12)) : Seed := seed nine b c

#print axioms nine
end Kol.Columns
