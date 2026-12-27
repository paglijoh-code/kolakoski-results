import ColScan
import ColNine
import ColEleven
import ColTwelve

namespace Kol.Columns

theorem eleven : Transfer (ones 9) 27 25 (ones 11) :=
  sweep_ok (ones 11) 14 9 2 checked11

theorem twelve : Transfer (ones 11) 27 26 (ones 12) :=
  sweep_ok (ones 12) 13 11 2 checked12

/-- Lemma 5, including all three exhaustive transfers. -/
theorem lemma5 : Seed := seedFromNine eleven twelve

#print axioms lemma5
end Kol.Columns
