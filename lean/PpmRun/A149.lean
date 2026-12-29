import PpmNative

namespace Kol.Ppm
theorem a149 : search 26 25000 false 4096 312475648 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a149
end Kol.Ppm
