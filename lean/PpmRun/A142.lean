import PpmNative

namespace Kol.Ppm
theorem a142 : search 26 25000 false 4096 297795584 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a142
end Kol.Ppm
