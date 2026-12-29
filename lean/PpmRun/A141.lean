import PpmNative

namespace Kol.Ppm
theorem a141 : search 26 25000 false 4096 295698432 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a141
end Kol.Ppm
