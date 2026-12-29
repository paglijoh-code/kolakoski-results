import PpmNative

namespace Kol.Ppm
theorem a117 : search 26 25000 false 4096 245366784 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a117
end Kol.Ppm
