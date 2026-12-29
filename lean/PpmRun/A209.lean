import PpmNative

namespace Kol.Ppm
theorem a209 : search 26 25000 false 4096 438304768 4 524288 ≠ 0 :=
  of_part (by native_decide)
#print axioms a209
end Kol.Ppm
